import Ternary.ActiveCore
import Ternary.Crossing

/-! A cyclic orientation on five coordinates gives an exact double cover
realizing all five pure, aligned, clustered lines through the origin. -/
namespace Ternary.Active.Wheel
open Lower Chart Refine SupportCode
variable {d : Nat}

private def addLetter (x : Fin 3) (b : Box d) : Box (d+1) := (.one x,b)

def fill : {n : Nat} → (Point n → Nat) → List (Box n)
  | 0, f => List.replicate (f ()) ()
  | n+1, f =>
    (fill (n:=n) (fun p => f (0,p))).map (addLetter 0) ++
    (fill (n:=n) (fun p => f (1,p))).map (addLetter 1) ++
    (fill (n:=n) (fun p => f (2,p))).map (addLetter 2)

theorem tally_fill (f : Point d → Nat) (p : Point d) : tally (fill f) p = f p := by
  induction d with
  | zero =>
    change total (fill f) (fun b => 1) = f ()
    rw [total_const,Nat.one_mul,fill]
    exact List.length_replicate ..
  | succ n ih =>
    have sub (v : Fin 3) :
        total ((fill (n:=n) (fun q => f (v,q))).map (addLetter v)) (fun b => hit b p) =
        (if p.1 = v then 1 else 0)* f (v,p.2) := by
      rw [← ih (fun q => f (v,q)) p.2]
      have e : ∀ (s : List (Box n)),
          total (s.map (addLetter v)) (fun b => hit b p) =
          (if p.1 = v then 1 else 0) * tally s p.2 := by
        intro s; induction s with
        | nil => simp [tally]
        | cons x xs he =>
          change _ = _ * (hit x p.2 + tally xs p.2)
          rw [List.map_cons, total_cons, Nat.mul_add, he]
          rfl
      exact e _
    change total (fill f) (fun b => hit b p) = _
    have ap (s t : List (Box (n+1))) (g : Box (n+1) → Nat) :
        total (s ++ t) g = total s g + total t g := by simp [total]
    rw [fill,ap,ap,sub,sub,sub]
    rcases (show p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 by omega) with a|a|a <;>
      conv => rhs; change f (p.1,p.2)
    all_goals simp [a]

theorem atom (f : Point d → Nat) (c : Window d) (b : Box d) (hb : b ∈ fill f) :
    vol c b ≤ 1 ∧ ∀ j, markAt c b j = 0 := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,fun j => Fin.elim0 j⟩
  | succ n ih =>
    have aux (x : Fin 3) (v : Box n) (hv : v ∈ fill (n:=n) (fun p => f (x,p))) :
        vol c (.one x,v) ≤ 1 ∧ ∀ j, markAt c (.one x,v) j = 0 := by
      obtain ⟨w,k⟩ := ih _ c.2 v hv
      constructor
      · have s : overlap c.1 (.one x) ≤ 1 := by cases e : c.1 <;> simp [overlap,Side.hit] <;> grind
        exact Nat.le_trans (Nat.mul_le_mul s w) (by decide)
      · intro j
        cases j using Fin.cases with
        | zero => simp [markAt,isPair]
        | succ j => simp [markAt,k]
    simp only [fill,List.mem_append,List.mem_map] at hb
    rcases hb with ((⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩)
    · exact aux 0 v hv
    · exact aux 1 v hv
    · exact aux 2 v hv

private def row (a b c e f : Fin 3) : Box 5 :=
  (.omitOne a,.omitOne b,.omitOne c,.omitOne e,.omitOne f,())

/-- Each entry is the omitted letter. Two constant words, followed by
all cyclic shifts of 01122. -/
def seed : List (Box 5) :=
  [row 2 2 2 2 2,row 1 1 1 1 1,row 0 1 1 2 2,row 2 0 1 1 2,
    row 2 2 0 1 1,row 1 2 2 0 1,row 1 1 2 2 0]

def deficit (p : Point 5) := 2 - tally seed p
def cover := seed ++ fill deficit

set_option maxHeartbeats 5000000 in
theorem exact_two : Double cover := by
  have k : ∀ a b c e f : Fin 3, tally seed (a,b,c,e,f,()) ≤ 2 := by decide +kernel
  intro p
  have s := k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
  have e : tally seed p ≤ 2 := s
  have eq : tally cover p = tally seed p + tally (fill deficit) p := by simp [tally,cover]
  rw [eq,tally_fill,deficit,Nat.add_sub_of_le e]

set_option maxHeartbeats 5000000 in
theorem size : cover.length = 269 := by decide +kernel

def origin : Window 5 := (some 0,some 0,some 0,some 0,some 0,())
def atCut (i : Fin 5) (u : Cut) := put origin i u

theorem bit (c : Window 5) (j : Fin 5) : field cover j c = field seed j c := by
  have z : field (fill deficit) j c = 0 := by
    have hx : (fill deficit).map (fun b => markAt c b j) =
        (fill deficit).map (fun _ => 0) :=
      List.map_congr_left (fun b h => (atom deficit c b h).2 j)
    unfold field total
    rw [hx]
    exact (total_const _ 0).trans (Nat.zero_mul _)
  have := show field cover j c = field seed j c + field (fill deficit) j c by
    simp [cover,field,total]
  omega

def valAt (c : Window 5) :=
  count seed c + (mass c (fun _ => 2) - total seed (vol c))

theorem hits (c : Window 5) : count cover c = valAt c := by
  have hx : (fill deficit).map (oddHit c) = (fill deficit).map (vol c) := by
    apply List.map_congr_left
    intro b hb
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (atom deficit c b hb).1)
  have e := mass_tally c cover
  rw [show tally cover = (fun _ => 2) from funext exact_two] at e
  simp only [valAt,count,cover,total,List.map_append,List.sum_append,hx] at e ⊢
  omega

end Ternary.Active.Wheel
