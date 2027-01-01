import Ternary.SorrelClusterScale

/-! Doubling the list in the upper-tail estimate. -/
namespace Ternary.SorrelCluster
open Cycle Lift
set_option maxHeartbeats 15360000
set_option maxRecDepth 15366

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
theorem twice (w : 1280≤n) (s : 5*n≤12*m) (t : A.length≤2^n) : LowCost (A++A) m := by
  have v : 4*2^n*2^n≤3^n*2^m := scale (by decide)
    (SorrelPacked.extend (by decide) (by decide +kernel) w) s
  unfold LowCost
  rw [List.length_append]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*(A.length+A.length)≤4*2^n)) v

theorem light (c : LowCost (A++A) m) : avg (heavy A m)+avg (heavy A m)≤half := by
  have s := SorrelRare.bound c
  have z (y : Point n) : energy (A++A) y=energy A y+energy A y := by
    unfold energy
    rw [SorrelExchange.join]
  rw [show energy (A++A)=(fun y => energy A y+energy A y) from funext z,
    SorrelProfile.plus,Rat.mul_add] at s
  unfold heavy
  rwa [SorrelProfile.scale]

end Ternary.SorrelCluster
