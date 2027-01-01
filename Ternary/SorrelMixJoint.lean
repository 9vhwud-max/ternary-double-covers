import Ternary.SorrelMixThreshold

/-! One pair of owners meeting all quotas. -/
namespace Ternary.SorrelMix
open Cycle Lift
set_option maxHeartbeats 15160000
set_option maxRecDepth 15166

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
theorem owners (h : Double A) (c : LowCost A m) (L : List ι)
    (X : ι → Face n) (u : ι → Nat) (s : L.length≤2^r)
    (q : ∀ i∈L, u i+r+3≤stages (count (X i))) :
    ∃ y, ∀ b∈A, hit b y=1 →
      singles b<m ∧ ∀ i∈L, u i<singletons (X i) b :=
  SorrelSafe.point h c L X u (budget L X u s q)

end Ternary.SorrelMix
