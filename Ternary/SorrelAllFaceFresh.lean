import Ternary.SorrelAllFaceAvoid

/-! An escaping occurrence must be new. -/
namespace Ternary.SorrelAllFace
open Cycle Lift
set_option maxHeartbeats 15200000
set_option maxRecDepth 15206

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
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
theorem new {L : List (Box n)} (s : Escape L j u) : u∉L := by
  intro k
  have t := s u k u k
  rw [SorrelDemandSet.left] at t
  omega

theorem positive {L : List (Box n)} (s : Escape L j u) (q : v∈L) :
    j<fresh v v u := s v q v q

end Ternary.SorrelAllFace
