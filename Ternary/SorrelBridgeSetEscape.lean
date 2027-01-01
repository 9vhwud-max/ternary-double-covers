import Ternary.SorrelBridgeSetNumbers

/-! A long list whose full owner pairs escape all past tests. -/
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
theorem family (h : Double A) (t : A.length≤2^n) (p : 2*r+j+5≤stages (n/6)) :
    ∃ P : List (Point n), P.length=2^r+1 ∧ P.Nodup ∧ Trail A (limit n) j P := by
  have l : 1≤stages (n/6) := by omega
  have w : n/6≤n := by omega
  obtain ⟨P,s,q⟩ := SorrelLargeHit.long h (cutoff t l w)
    (arithmetic l w).2.2.1 p (Nat.le_refl _)
  exact ⟨P,s,SorrelTotals.nodup h q,q⟩

end Ternary.SorrelBridgeSet
