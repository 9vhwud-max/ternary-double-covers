import Ternary.SorrelHiddenBlocks

/-! An explicit covering number at positive radius. -/
namespace Ternary.SorrelHidden
open Cycle Lift
set_option maxHeartbeats 15270000
set_option maxRecDepth 15276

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
open SorrelBridgeSet (limit)
open HemlockWidth (profile)
open HemlockTeller (census occurs)
open HemlockMaps (patterns)
open SorrelTwinBlock (blank)
theorem wide (h : Double A) (t : A.length≤2^n) {L : List (Box n)}
    (q : ∀ b∈L, singles b<limit n)
    (p : r+j+3≤stages (7*n/12)) (s : Shields A L (limit n) j) :
    2^r<L.length := by
  have v : 1≤stages (7*n/12) := by omega
  have d : 7*n/12≤n := by omega
  exact barrier h (SorrelBridgeSet.cutoff t v d) q (SorrelBridgeSet.arithmetic v d).2.2.2 p s

end Ternary.SorrelHidden
