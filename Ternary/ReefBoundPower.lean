import Ternary.ReefProofBetter

/-! From an exact rational power to a strict comparison with the square root scale. -/
namespace Ternary.ReefBound
open Cycle Lift
set_option maxHeartbeats 9980000
set_option maxRecDepth 9986

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
open ReefCompact (Envelope)
open ReefProof (Rate)
theorem lift (a : n^51*e^100≤C*U^100) (l : L^50*C<n) (u : 0<U) :
    n*(L*n*e^2)^50<n*(U^2)^50 := by
  calc
    _ = L^50*(n^51*e^100) := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,
        show 2*50=100 by decide,show n^51=n^50*n from Nat.pow_succ _ 50]
      ac_rfl
    _ ≤ L^50*(C*U^100) := Nat.mul_le_mul_left _ a
    _ = L^50*C*U^100 := (Nat.mul_assoc _ _ _).symm
    _ < n*U^100 := Nat.mul_lt_mul_of_pos_right l (Nat.pow_pos u)
    _ = n*(U^2)^50 := by rw [←Nat.pow_mul]

theorem comparison (a : n^51*e^100≤C*U^100) (l : L^50*C<n) (u : 0<U) :
    L*n*e^2<U^2 := by
  apply Nat.lt_of_not_ge
  intro w
  have m := Nat.mul_le_mul_left n (Nat.pow_le_pow_left w 50)
  exact Nat.not_le_of_lt (lift a l u) m

end Ternary.ReefBound
