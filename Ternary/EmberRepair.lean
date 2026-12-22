import Ternary.EmberAxisFill
import Ternary.DawnNine

/-! Restore a mixed instance of multiplicity two from an arbitrary
even profile. At an excess point delete masks before ordinary boxes. -/
namespace Ternary.Ember
open Lower Chart Cycle DawnMix EmberAxis
set_option maxHeartbeats 1800000
variable {d : Nat}

private theorem dropList (A : List (Box d)) (X : List (Point d))
    (h : ∀ y, total X (fun x => dot x y) ≤ tally A y) :
    ∃ B : List (Box d), B.length ≤ A.length + X.length*(d-1) ∧
      ∀ y, tally B y + total X (fun x => dot x y) = tally A y := by
  induction X generalizing A with
  | nil => exact ⟨A, by simp,fun y => by simp [total]⟩
  | cons x X ih =>
    have a := h x
    rw [total_cons,show dot x x = 1 by simp [dot]] at a
    obtain ⟨B,k,w⟩ := erase A x (by omega)
    obtain ⟨C,l,z⟩ := ih B (fun y => by
      have e := h y
      rw [total_cons,←w] at e
      omega)
    refine ⟨C,?_,fun y => ?_⟩
    · rw [List.length_cons,Nat.succ_mul];omega
    · rw [total_cons,←w];have := z y;omega

theorem dropCounts (A : List (Box d)) (f : Point d → Nat)
    (h : ∀ y, f y ≤ tally A y) :
    ∃ B : List (Box d), B.length ≤ A.length + volume f*(d-1) ∧
      ∀ y, tally B y + f y = tally A y := by
  obtain ⟨X,p,t⟩ := enumerate f
  obtain ⟨B,q,w⟩ := dropList A X (fun y => by rw [t];exact h y)
  exact ⟨B,by rw [p] at q;exact q,fun y => by rw [←t];exact w _⟩

def gap (k : Nat) := 1-k
def extraOrd (s : Nat) := s/2-1
def cuts (k s : Nat) := (k-1)+extraOrd s

theorem repairEven (A B : List (Box d)) (g : Point d → Nat)
    (h : ∀ y, tally A y + 2*tally B y = 2*g y) :
    ∃ L M : List (Box d), Mixed L M ∧
      L.length + M.length ≤ A.length + B.length +
        volume (fun y => gap (g y)) + volume (fun y => cuts (g y) (tally A y))*(d-1) := by
  let U := fun y => 2*extraOrd (tally A y)
  let V := fun y => g y - 1 - extraOrd (tally A y)
  have e (y) : U y ≤ tally A y ∧ V y ≤ tally B y ∧
      U y + V y = cuts (g y) (tally A y) := by
    have := h y
    unfold U V cuts extraOrd;omega
  obtain ⟨L,p,w⟩ := dropCounts A U fun y => (e y).1
  obtain ⟨N,q,t⟩ := dropCounts B V fun y => (e y).2.1
  obtain ⟨P,a,b⟩ := masksFor (fun y => gap (g y))
  refine ⟨L,N++P,?_,?_⟩
  · intro y
    rw [count_join,b]
    have := h y;have := w y;have := t y
    unfold U V extraOrd gap at *
    omega
  · rw [List.length_append,a,←funext (fun y => (e y).2.2),volume_add,Nat.add_mul]
    omega

theorem repaired (lo : Floor d) (A B : List (Box d)) (g : Point d → Nat)
    (h : ∀ y, tally A y + 2*tally B y = 2*g y) :
    2^d ≤ A.length + B.length + volume (fun y => gap (g y)) +
      volume (fun y => cuts (g y) (tally A y))*(d-1) := by
  obtain ⟨L,M,p,w⟩ := repairEven A B g h
  exact Nat.le_trans (lo _ _ p) w

end Ternary.Ember
