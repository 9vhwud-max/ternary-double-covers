import Ternary.FreesiaJointWindow

/-! Remove the common factor in the pair count. -/
namespace Ternary.FreesiaSpread
open Cycle Lift
set_option maxHeartbeats 17420000
set_option maxRecDepth 17426

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
open FreesiaJoint
theorem cancel_pairs {A D : Nat} (p : 2≤n)
    (h : n*A≤FreesiaScale.cost n*D+A) : 2*A≤n*D := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le p
  have e := congrArg (·*D) (cost_eq (2+u))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos u)
  grind

end Ternary.FreesiaSpread
