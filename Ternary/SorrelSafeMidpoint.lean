import Ternary.SorrelBroadLower

/-! Combining the upper and lower charges at one ambient word. -/
namespace Ternary.SorrelSafe
open Cycle Lift
set_option maxHeartbeats 15150000
set_option maxRecDepth 15156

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
open SorrelBroad (heavy)
def risks (A : List (Box n)) (L : List ι) (X : ι → Face n)
    (u : ι → Nat) (y : Point n) := tot L (fun i => poor A (X i) (u i) y)

theorem mean (h : Double A) (L : List ι) (X : ι → Face n) (u : ι → Nat)
    (p : tot L (fun i => toll (X i) (u i))<leak*half) :
    avg (risks A L X u)<half := by
  apply (Rat.mul_lt_mul_left SorrelStep.positive).mp
  have t : leak*avg (risks A L X u)≤tot L (fun i => toll (X i) (u i)) := by
    unfold risks
    rw [SorrelProfile.swap,←SorrelSum.scale]
    exact SorrelSum.mono (fun _ _ => SorrelCounted.mean h _ _)
  grind

theorem locate (h : Double A) (c : LowCost A m) (L : List ι)
    (X : ι → Face n) (u : ι → Nat) (p : tot L (fun i => toll (X i) (u i))<leak*half) :
    ∃ y, heavy A m y+risks A L X u y<1 := by
  apply SorrelCore.choose
  rw [SorrelProfile.plus]
  have v : avg (heavy A m)≤half := by
    unfold heavy
    rw [SorrelProfile.scale]
    exact SorrelRare.bound c
  have t := mean h L X u p
  have k := halves
  grind

end Ternary.SorrelSafe
