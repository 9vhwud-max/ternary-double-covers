import Ternary.ReefLadderExact

/-! A uniform relative excess bound of order n to the negative 87 over 170. -/
namespace Ternary.ReefLadder
open Cycle Lift
set_option maxHeartbeats 9990000
set_option maxRecDepth 9996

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
set_option exponentiation.threshold 1024
open ForkSolution (alphabet arity rate)
theorem upper : ∃ C : Nat, 0<C ∧ ∀ n : Nat, ∃ e : Nat,
    Realized n (2^n+e) ∧ n^87*e^170≤C*(2^n)^170 := sharper

theorem witnesses : ∃ C : Nat, 0<C ∧ ∀ n : Nat, ∃ L : List (Box n),
    Double L ∧ 2^n≤L.length ∧ n^87*(L.length-2^n)^170≤C*(2^n)^170 := by
  obtain ⟨C,u,v⟩ := upper
  refine ⟨C,u,?_⟩
  intro n
  obtain ⟨e,⟨L,m,q⟩,s⟩ := v n
  refine ⟨L,m,?_,?_⟩
  · rw [q]; exact Nat.le_add_right _ _
  rw [q,Nat.add_sub_cancel_left]
  exact s

end Ternary.ReefLadder
