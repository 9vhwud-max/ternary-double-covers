import Ternary.DawnBins

/-! Exact compression on a common tail: the two positive multiplicities
are coded separately, with the full set split into a singleton and a pair. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix
set_option maxHeartbeats 2600000
abbrev I := Fin 3

def pieces : Bool → Bool → Bool → List Side
  | false,false,false => []
  | true,false,false => [.one 0]
  | false,true,false => [.one 1]
  | false,false,true => [.one 2]
  | false,true,true => [.omitOne 0]
  | true,false,true => [.omitOne 1]
  | true,true,false => [.omitOne 2]
  | true,true,true => [.one 0,.omitOne 0]

def splitSide (g : I → Nat) (k : Nat) :=
  pieces (g 0 == k) (g 1 == k) (g 2 == k)

def active (a : Nat) := if a=0 then 0 else 1
def repeats (a b c : Nat) :=
  if (0<a ∧ a=b) ∨ (0<a ∧ a=c) ∨ (0<b ∧ b=c) then 1 else 0
def cost (g : I → Nat) := (splitSide g 1).length + (splitSide g 2).length

theorem splitHit (g : I → Nat) (k : Nat) (i : I) :
    total (splitSide g k) (fun s => s.hit i) = if g i = k then 1 else 0 := by
  have e (a b c : Bool) :
      total (pieces a b c) (fun s => s.hit i) =
      if (if i=0 then a else if i=1 then b else c) then 1 else 0 := by
    revert a b c i;decide
  rw [splitSide,e]
  rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> simp

theorem costRule (g : I → Nat) (h : ∀ i, g i ≤ 2) :
    cost g + repeats (g 0) (g 1) (g 2) = active (g 0) + active (g 1) + active (g 2) ∧
    cost g ≤ 2 := by
  have e : ∀ a b c : I,
      let n := (pieces (a.val==1) (b.val==1) (c.val==1)).length +
        (pieces (a.val==2) (b.val==2) (c.val==2)).length
      n + repeats a.val b.val c.val = active a.val + active b.val + active c.val ∧
      n ≤ 2 := by decide
  exact e ⟨g 0,Nat.lt_succ_of_le (h 0)⟩ ⟨g 1,Nat.lt_succ_of_le (h 1)⟩
    ⟨g 2,Nat.lt_succ_of_le (h 2)⟩

theorem minimal (g : I → Nat) (h : ∀ i, g i ≤ 2) (L M : List Side)
    (p : ∀ i, total L (fun s => s.hit i) + 2*total M (fun s => s.hit i) = g i) :
    cost g ≤ L.length + M.length := by
  rcases Nat.le_total 2 (L.length+M.length) with enough|few
  · exact Nat.le_trans (costRule g h).2 enough
  by_cases e : 2 = L.length + M.length
  · rw [←e];exact (costRule g h).2
  have one (s : Side) : cost (fun i => s.hit i) = 1 ∧
      cost (fun i => 2*s.hit i) = 1 := by
    cases s with
    | one v | omitOne v => revert v;decide
  rw [←funext p]
  cases L with
  | nil =>
    cases M with
    | nil => decide
    | cons s m =>
      have em : m=[] := List.length_eq_zero_iff.mp (by simp only [List.length_nil,List.length_cons] at *;omega)
      rw [em];simp [(one s).2]
  | cons s l =>
    have el : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at *;omega)
    have em : M=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at *;omega)
    rw [el,em];simp [one]

variable {α : Type} {d : Nat}

/-- A list of underlying tails; functions returning a profile for each. -/
def push (t : Box d) (s : Side) : Box (d+1) := (s,t)

def pack (L : List α) (b : α → Box d) (g : α → I → Nat) (k : Nat) : List (Box (d+1)) :=
  L.flatMap fun u => (splitSide (g u) k).map (push (b u))

theorem packPrice (L : List α) (b : α → Box d) (g : α → I → Nat) :
    (pack L b g 1).length + (pack L b g 2).length = total L (fun u => cost (g u)) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    simp only [pack,List.flatMap_cons,List.length_append,List.length_map,total_cons,cost] at *
    omega

theorem packTrace (L : List α) (b : α → Box d) (g : α → I → Nat) (k : Nat) (i : I)
    (x : Point d) :
    tally (pack L b g k) (i,x) = total L (fun u => (if g u i=k then 1 else 0) * hit (b u) x) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    have e : pack (u::L) b g k =
        ((splitSide (g u) k).map (push (b u))) ++ pack L b g k := by simp [pack]
    rw [e]
    erw [Cycle.count_join,ih,total_cons,←splitHit]
    have t (l : List Side) :
        tally (d:=d+1) (l.map (push (b u))) (i,x) =
          total l (fun s => s.hit i) * hit (b u) x := by
      induction l with
      | nil => simp [tally]
      | cons s l ih =>
        rw [List.map_cons,total_cons,Nat.add_mul,←ih]
        rfl
    erw [t]

theorem reassemble (L : List α) (b : α → Box d) (g : α → I → Nat)
    (h : ∀ u ∈ L, ∀ i, g u i ≤ 2) (p : ∀ i x, total L (fun u => g u i * hit (b u) x) = 2) :
    Mixed (pack L b g 1) (pack L b g 2) := by
  intro t;obtain ⟨i,x⟩ := t
  rw [packTrace,packTrace,←total_scale,←total_plus]
  apply Eq.trans _ (p i x)
  have eq (u) (hu : u ∈ L) :
      (if g u i=1 then 1 else 0)*hit (b u) x + 2*((if g u i=2 then 1 else 0)*hit (b u) x) =
      g u i * hit (b u) x := by
    have := h u hu i
    rcases (show g u i=0 ∨ g u i=1 ∨ g u i=2 by omega) with e|e|e <;> simp [e]
  exact Nat.le_antisymm (total_le _ _ _ (fun u hu => Nat.le_of_eq (eq u hu)))
    (total_le _ _ _ (fun u hu => Nat.le_of_eq (eq u hu).symm))

end Ternary.JadeDiag
