import Ternary.SorrelPrescribeKeep

/-! A bound on the loss and exclusion of repetitions. -/
namespace Ternary.SorrelPrescribe
open Cycle Lift
set_option maxHeartbeats 15330000
set_option maxRecDepth 15336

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
theorem loss (p : ∀ I y, 0≤f I y) (Q P : List (Point n)) :
    (P.length:Rat)≤(keep f Q P).length+bill f Q P := by
  induction P generalizing Q with
  | nil => simp [keep,bill,Rat.add_zero]
  | cons z P ih =>
    have a := ih (z::Q)
    have b := p (Q++P) z
    rw [keep,bill,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    split
    · rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
      grind
    grind

theorem distinct (p : ∀ I y, f I y<1 → y∉I) (Q P : List (Point n)) :
    (keep f Q P).Nodup := by
  induction P generalizing Q with
  | nil => exact List.nodup_nil
  | cons z P ih =>
    rw [keep]
    split
    · rename_i h
      refine List.nodup_cons.mpr ⟨?_,ih (z::Q)⟩
      intro v
      exact p _ z h (List.mem_append.mpr (Or.inr (subset _ _ _ _ v)))
    exact ih _

end Ternary.SorrelPrescribe
