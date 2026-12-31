import Ternary.ReefBoundPower

/-! A vanishing normalized square excess, in integer form. -/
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
theorem tail (L : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀≤n → ∃ e : Nat, Realized n (2^n+e) ∧ L*n*e^2<4^n := by
  obtain ⟨C,_,u⟩ := ReefProof.improved
  refine ⟨L^50*C+1,?_⟩
  intro n h
  obtain ⟨e,p,q⟩ := u n
  refine ⟨e,p,?_⟩
  have w := comparison q (show L^50*C<n from h) (Nat.two_pow_pos _)
  rw [←Nat.pow_mul,Nat.mul_comm n 2,Nat.pow_mul] at w
  exact w

end Ternary.ReefBound
