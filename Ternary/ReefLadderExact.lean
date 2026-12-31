import Ternary.ReefBoundTail

/-! A sharper ratio at the same finite substitution depth. -/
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
theorem strict : (base arity alphabet)^87<rate^170 := by decide

theorem sharper : Rate 87 170 := by
  obtain ⟨D,_⟩ := ForkSolution.block
  exact ReefProof.sufficient D ForkSolution.ample ForkSolution.twice GroveMacro.slope
    (Nat.le_of_lt strict)

end Ternary.ReefLadder
