import Ternary.SorrelSliceBookAll

/-! Removal of the ordering hypothesis. -/
namespace Ternary.SorrelHashless
open Cycle Lift
set_option maxHeartbeats 15410000
set_option maxRecDepth 15416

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
open SorrelHamming (narrow test)
open SorrelSliceBook (Clear)
theorem select (h : Double A) (c : LowCost (A++A) m)
    (d : k+2*m≤n+2) (p : 2*r+j+8≤stages k) :
    ∃ P : List (Point n), 2^r<P.length ∧ P.Nodup ∧ Clear A m j P := by
  have s := SorrelHamming.budget h c d p
  obtain ⟨P,l,q,e⟩ := SorrelChoose.select s (SorrelHamming.positive A m j)
    (SorrelWitnesses.distinct h)
  exact ⟨P,l,q,SorrelSliceBook.all e⟩

end Ternary.SorrelHashless
