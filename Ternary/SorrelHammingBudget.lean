import Ternary.SorrelHammingSmall

/-! The charge against every other sampled point. -/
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
def test (A : List (Box n)) (m j : Nat) (P : List (Point n)) := fee A m j (narrow A m P)

theorem budget (h : Double A) (c : LowCost (A++A) m)
    (d : k+2*m≤n+2) (p : 2*r+j+8≤stages k) :
    Budget (test A m j) (2*2^r) half := by
  intro P t
  have l : P.length≤2^(r+1) := by rw [Nat.pow_succ];omega
  exact SorrelCodebook.bound h c (size h l) (fun _ s => (mem.mp s).2) d (by omega)

theorem positive (A : List (Box n)) (m j : Nat) (P : List (Point n)) (y : Point n) :
    0≤test A m j P y := by
  have t : 0≤risks A (pairs (narrow A m P)) mask (fun _ => j) y :=
    SorrelSum.nonneg (fun e _ => SorrelCounted.positive A (mask e) j y)
  have b := SorrelBroad.positive A m y
  unfold test fee
  grind

end Ternary.SorrelHamming
