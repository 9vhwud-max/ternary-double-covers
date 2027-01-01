import Ternary.SorrelHashlessSelect

/-! Both actual owners separate in every orientation. -/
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
theorem symmetric (h : Double A) (t : A.length≤2^n) (p : 2*r+j+8≤stages (n/6)) :
    ∃ P : List (Point n), 2^r<P.length ∧ P.Nodup ∧ Clear A (limit n) j P := by
  have v : 1280≤n := by unfold stages band at p;omega
  have q := SorrelBridgeSet.arithmetic (k:=n/6) (n:=n) (by omega) (by omega)
  exact select h (SorrelCluster.twice v q.2.1 t) q.2.2.1 p

end Ternary.SorrelHashless
