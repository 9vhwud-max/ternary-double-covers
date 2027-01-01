import Ternary.SorrelCorePick

/-! Excluding a low-singleton occurrence, not just a low average. -/
namespace Ternary.SorrelCore
open Cycle Lift
set_option maxHeartbeats 14980000
set_option maxRecDepth 14986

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
def Safe (A : List (Box n)) (x : Face n) (j : Nat) (y : Point n) :=
  ∀ b∈A, hit b (patch x y)=1 → j<singletons x b

theorem safe {x : Face n} {y : Point n} (p : bad A x j y<1) : Safe A x j y := by
  intro b z k
  have v := entry z (SorrelExtreme.nonneg x j y)
  by_cases q : singletons x b≤j
  · have t : charge x j y b=1 := by simp [charge,q,k]
    unfold bad at p
    grind
  omega

end Ternary.SorrelCore
