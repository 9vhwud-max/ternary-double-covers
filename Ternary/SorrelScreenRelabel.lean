import Ternary.SorrelJointMany

/-! The chosen directions do not depend on the frozen trits. -/
namespace Ternary.SorrelScreen
open Cycle Lift
set_option maxHeartbeats 15100000
set_option maxRecDepth 15106

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
theorem copy (x : Face n) (b : Box n) (z : Point n) :
    singletons (relabel x z) b=singletons x b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [singletons,relabel,singletons,ih]
    cases h : x.1 <;> simp

theorem mix (a b c : Rat) :
    third*((a+b+c))=third*a+third*b+third*c := by grind

theorem uniform (a : Rat) : third*(a+a+a)=a := SorrelForce.free a

end Ternary.SorrelScreen
