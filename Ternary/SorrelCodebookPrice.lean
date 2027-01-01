import Ternary.SorrelClusterQuarter

/-! Duplicating the full list of tests. -/
namespace Ternary.SorrelCodebook
open Cycle Lift
set_option maxHeartbeats 15370000
set_option maxRecDepth 15376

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
theorem price (h : Double A) (R : List ι) (X : ι → Face n) (u : ι → Nat)
    (s : R.length≤2^r) (q : ∀ i∈R, u i+r+4≤stages (count (X i))) :
    avg (risks A R X u)+avg (risks A R X u)<half := by
  have t : (R++R).length≤2^(r+1) := by rw [List.length_append,Nat.pow_succ];omega
  have w (i : ι) (v : i∈R++R) : u i+(r+1)+3≤stages (count (X i)) := by
    have l := q i ((List.mem_append.mp v).elim id id)
    omega
  have e := SorrelSafe.mean h _ _ _ (SorrelMix.budget (R++R) X u t w)
  unfold risks at *
  simp only [SorrelExchange.join,SorrelProfile.plus] at e
  exact e

end Ternary.SorrelCodebook
