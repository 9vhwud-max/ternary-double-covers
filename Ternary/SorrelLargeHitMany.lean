import Ternary.SorrelLargeHitStep

/-! An exponential chronological family. -/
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
theorem long (h : Double A) (c : LowCost A m) (w : k+2*m≤n+2)
    (p : 2*r+j+5≤stages k) {t : Nat} (a : t≤2^r+1) :
    ∃ P, P.length=t ∧ Trail A m j P := by
  induction t with
  | zero => exact ⟨[],rfl,True.intro⟩
  | succ t ih =>
    obtain ⟨P,l,s⟩ := ih (by omega)
    obtain ⟨z,q⟩ := step h c s (by omega) w p
    exact ⟨z::P,by simp [l],q⟩

end Ternary.SorrelLargeHit
