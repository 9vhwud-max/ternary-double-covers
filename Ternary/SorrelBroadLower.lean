import Ternary.SorrelBroadUpper

/-! A unit charge for a box missing a prescribed quota. -/
namespace Ternary.SorrelBroad
open Cycle Lift
set_option maxHeartbeats 15140000
set_option maxRecDepth 15146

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
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
theorem enough {y : Point n} (h : poor A x j y<1) (s : u∈A) (p : hit u y=1) :
    j<singletons x u := by
  have v := SorrelCore.entry s (f:=checkBox x j y) (fun b => by
    unfold checkBox
    split
    · exact Rat.natCast_nonneg
    exact Rat.le_refl)
  by_cases t : singletons x u≤j
  · have g : checkBox x j y u=1 := by simp [checkBox,t,p]
    unfold poor at h
    grind
  omega

end Ternary.SorrelBroad
