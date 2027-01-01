import Ternary.SorrelCountedBad

/-! A volume budget for any subset of directions. -/
namespace Ternary.SorrelCounted
open Cycle Lift
set_option maxHeartbeats 15110000
set_option maxRecDepth 15116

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
theorem mean (h : Double A) (x : Face n) (j : Nat) :
    leak*avg (poor A x j)≤toll x j := by
  rw [←SorrelScreen.average x (poor A x j),←SorrelProfile.scale]
  conv => rhs; rw [←SorrelProfile.constant n (toll x j)]
  apply SorrelProfile.mono
  intro z
  simp only [patching]
  have u := SorrelSparse.average h (relabel x z) j
  unfold toll at u ⊢
  rwa [SorrelRank.fixed] at u

end Ternary.SorrelCounted
