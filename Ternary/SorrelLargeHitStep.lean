import Ternary.SorrelTotalsSimple

/-! Extending a chronological certificate. -/
namespace Ternary.SorrelLargeHit
open Cycle Lift
set_option maxHeartbeats 15240000
set_option maxRecDepth 15246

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
theorem step (h : Double A) (c : LowCost A m) (s : Trail A m j P)
    (l : P.length≤2^r) (w : k+2*m≤n+2) (p : 2*r+j+5≤stages k) :
    ∃ z, Trail A m j (z::P) := by
  have d : (past A P).length≤2*2^r := by
    rw [SorrelPatchWord.count h]
    exact Nat.mul_le_mul_left _ l
  obtain ⟨z,q⟩ := SorrelAllFace.avoid h c (past A P) d
    (fun _ t => SorrelTotals.bound s t) w p
  refine ⟨z,?_⟩
  rw [Trail]
  refine ⟨s,fun b t => ?_⟩
  exact q b (SorrelSmallBody.mem.mp t).1 (SorrelSmallBody.mem.mp t).2

end Ternary.SorrelLargeHit
