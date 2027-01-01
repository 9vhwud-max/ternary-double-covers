import Ternary.SorrelLargeHitMany

/-! A common cutoff on singleton counts. -/
namespace Ternary.SorrelBridgeSet
open Cycle Lift
set_option maxHeartbeats 15250000
set_option maxRecDepth 15256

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
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
open SorrelPatchWord (past)
open SorrelTotals (Trail)
def limit (n : Nat) := (5*n+11)/12

theorem arithmetic (p : 1≤stages k) (w : k≤n) :
    640≤n ∧ 5*n≤12*limit n ∧ n/6+2*limit n≤n+2 ∧ (7*n)/12+limit n≤n+1 := by
  unfold stages band at p
  unfold limit
  omega

theorem cutoff (t : A.length≤2^n) (p : 1≤stages k) (w : k≤n) :
    LowCost A (limit n) :=
  SorrelPacked.twelve (arithmetic p w).1 (arithmetic p w).2.1 t

end Ternary.SorrelBridgeSet
