import Ternary.HemlockGraphGate

/-! Local linearity and the zero return condition. -/
namespace Ternary.HemlockGraph
open Cycle Lift
set_option maxHeartbeats 13050000
set_option maxRecDepth 13056

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
theorem distribute (g : Gate) (f h : Letter → Bool) :
    collect g (fun a => f a ^^ h a) = (collect g f ^^ collect g h) := by
  have d : ∀ a x y : Bool, (a && (x ^^ y)) = ((a && x) ^^ (a && y)) := by decide
  have e : ∀ a b c d s t u v : Bool, ((a ^^ s) ^^ (b ^^ t) ^^ (c ^^ u) ^^ (d ^^ v)) =
      ((a ^^ b ^^ c ^^ d) ^^ (s ^^ t ^^ u ^^ v)) := by decide
  simp only [collect,pay,d]
  exact e _ _ _ _ _ _ _ _

theorem noReturn (g : Gate) (t : Bool) :
    collect g (fun a => send g a && t) = false := by
  cases t
  · simp [collect,pay]
  simpa using killed g

end Ternary.HemlockGraph
