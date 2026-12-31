import Ternary.ReefProofCriterion

/-! An actual double cover beating inverse square root overhead. -/
namespace Ternary.ReefProof
open Cycle Lift
set_option maxHeartbeats 9970000
set_option maxRecDepth 9976

open GroveBulk (Portal)
open Wrenlet (Built)
open ReefNumber (Yield)
open ReefPieces (price)
variable {k F A N h i j t d b r G L n m e c U T W C p q : Nat}
open ReefWindow (Window)
open ReefNotice (Target)
open ReefTest (base capital)
open ReefCompact (Envelope)
theorem improved : Rate 51 100 := by
  obtain ⟨k,F,A,⟨B⟩,v,u,_,w,t⟩ := GroveMacro.separated
  have j : base k F≤8*k*F :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2≤8))
  exact criterion B u v w (Nat.le_trans (Nat.pow_le_pow_left j 51) t)

theorem covers : ∃ C : Nat, 0<C ∧ ∀ n : Nat, ∃ e : Nat,
    Realized n (2^n+e) ∧ n^51*e^100≤C*(2^n)^100 := improved

end Ternary.ReefProof
