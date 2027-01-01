import Ternary.SorrelCodebookMean

/-! Ignore large comparison boxes, but keep both owners. -/
namespace Ternary.SorrelHamming
open Cycle Lift
set_option maxHeartbeats 15380000
set_option maxRecDepth 15386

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
open SorrelSafe (risks)
variable {L : List (Box n)} {Q : List (Point n)} {t : Nat}
open SorrelSeed (draw)
open SorrelFaceHit (Budget bill)
variable {f : List (Point n) → Point n → Rat}
open SorrelPrescribe (keep)
open SorrelCodebook (fee mask)
def narrow (A : List (Box n)) (m : Nat) (P : List (Point n)) :=
  (past A P).filter fun b => decide (singles b<m)

theorem mem : u∈narrow A m P ↔ u∈past A P ∧ singles u<m := by
  simp [narrow]

theorem size (h : Double A) (q : P.length≤2^r) :
    (narrow A m P).length≤2*2^r := by
  have z := SorrelPatchWord.count h P
  exact Nat.le_trans (List.length_filter_le _ _) (by omega)

end Ternary.SorrelHamming
