import Ternary.JadeDiagBudget
import Ternary.JadeDistDefs

/-! Optimality in the full dimension caps the number of occurrences
sharing a given tail even before any contraction. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix JadeDist
open scoped Classical
set_option maxHeartbeats 2300000
variable {d : Nat} {A M : List (Box (d+2))}

def strip (m : Cell → Nat) (t : Box d) (i : I) (k : Nat) : List (Box (d+2)) :=
  (splitSide (fun j => m (i,j)) k).map (fun s => push (d:=d+1) (push t s) (.one i))

def rows (m : Cell → Nat) (t : Box d) (k : Nat) :=
  strip m t 0 k ++ strip m t 1 k ++ strip m t 2 k

private theorem entry (m : Cell → Nat) (t : Box d) (k : Nat) (i j : I) (x : Point d) :
    tally (rows m t k) (i,j,x) = (if m (i,j)=k then 1 else 0)*hit t x := by
  have e (u : I) (L : List Side) :
      tally (d:=d+2) (L.map (fun s => push (d:=d+1) (push t s) (.one u))) (i,j,x) =
        (Side.one u).hit i * (total L (fun s => s.hit j) * hit t x) := by
    induction L with
    | nil => simp [tally]
    | cons a L ih =>
      rw [List.map_cons,total_cons,Nat.add_mul,Nat.mul_add,←ih]
      rfl
  have w (u : I) : tally (strip m t u k) (i,j,x) =
      (Side.one u).hit i * ((if m (u,j)=k then 1 else 0)*hit t x) := by
    unfold strip
    erw [e u]
    have f := splitHit (fun v => m (u,v)) k j
    rw [f]
  unfold rows
  erw [Cycle.count_join,Cycle.count_join,w,w,w]
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl <;> simp [Side.hit]

def rowPrice (m : Cell → Nat) := tri (fun i => cost (fun j => m (i,j)))

theorem rowLength (m : Cell → Nat) (t : Box d) :
    (rows m t 1).length + (rows m t 2).length = rowPrice m := by
  simp only [rows,strip,List.length_append,List.length_map,rowPrice,tri,cost]
  omega

theorem rowCap (m : Cell → Nat) (h : ∀ v, m v ≤ 2) : rowPrice m ≤ 6 := by
  have f (i : I) := (costRule (fun j => m (i,j)) (fun j => h (i,j))).2
  exact Nat.add_le_add (Nat.add_le_add (f 0) (f 1)) (f 2)

noncomputable def outside (t : Box d) (L : List (Box (d+2))) :=
  L.filter fun b => decide (rest b ≠ t)
noncomputable def times (t : Box d) (L : List (Box (d+2))) :=
  total L (fun b => if rest b=t then 1 else 0)

theorem lengthSplit (t : Box d) (L : List (Box (d+2))) :
    (outside t L).length + times t L = L.length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases a : rest b=t <;>
      simp [outside,times,a] at ih ⊢ <;> omega

private theorem tallySplit (t : Box d) (L : List (Box (d+2))) (i j : I) (x : Point d) :
    tally (outside t L) (i,j,x) + cell L t (i,j) * hit t x = tally L (i,j,x) := by
  induction L with
  | nil => simp [outside,tally,cell]
  | cons b L ih =>
    have e : hit b (i,j,x) = covers b (i,j) * hit (rest b) x := by
      exact (Nat.mul_assoc _ _ _).symm
    have cons (L : List (Box (d+2))) :
        tally (b::L) (i,j,x) = hit b (i,j,x)+tally L (i,j,x) := rfl
    by_cases a : rest b=t
    · have out : outside t (b::L) = outside t L := by simp [outside,a]
      rw [out,cons,e,a]
      simp only [cell,total_cons,ite_eq_left a,Nat.add_mul] at ih ⊢
      omega
    have out : outside t (b::L) = b :: outside t L := by simp [outside,a]
    rw [out,cons,cons]
    simp only [cell,total_cons,ite_eq_right a,Nat.zero_add] at ih ⊢;omega

theorem capped (h : Optimal A M) (t : Box d) :
    times t A + times t M ≤ rowPrice (amount A M t) ∧ rowPrice (amount A M t) ≤ 6 := by
  obtain ⟨x,e⟩ := DawnFind.attained t
  have w (i j : I) : tally (outside t A) (i,j,x) + 2*tally (outside t M) (i,j,x) +
      amount A M t (i,j) = 2 := by
    have u := tallySplit t A i j x
    have z := tallySplit t M i j x
    rw [e,Nat.mul_one] at u z
    have := h.1 (i,j,x)
    unfold amount;omega
  have small (v : Cell) : amount A M t v ≤ 2 := by obtain ⟨i,j⟩ := v;have := w i j;omega
  refine ⟨?_,rowCap _ small⟩
  let m := amount A M t
  have cut : Mixed (outside t A ++ rows m t 1) (outside t M ++ rows m t 2) := by
    intro y;obtain ⟨i,j,z⟩ := y
    erw [Cycle.count_join (outside t A),Cycle.count_join (outside t M),entry,entry]
    have f : (if m (i,j)=1 then 1 else 0)*hit t z +
        2*((if m (i,j)=2 then 1 else 0)*hit t z) = m (i,j)*hit t z := by
      have p : m (i,j) ≤ 2 := small _
      rcases (show m (i,j)=0 ∨ m (i,j)=1 ∨ m (i,j)=2 by omega) with a|a|a <;> simp [a]
    have m0 : m (i,j)*hit t z = cell A t (i,j)*hit t z + 2*(cell M t (i,j)*hit t z) :=
      by unfold m amount;rw [Nat.add_mul,Nat.mul_assoc]
    have := tallySplit t A i j z;have := tallySplit t M i j z
    have := h.1 (i,j,z);omega
  have a := h.2 _ _ cut
  rw [List.length_append,List.length_append] at a
  have := lengthSplit t A;have := lengthSplit t M;have := rowLength m t
  change times t A + times t M ≤ rowPrice m
  omega

end Ternary.JadeDiag
