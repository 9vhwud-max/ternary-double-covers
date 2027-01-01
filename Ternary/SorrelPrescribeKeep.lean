import Ternary.SorrelFaceHitTotal

/-! Simultaneous retention without recomputing any charge. -/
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
def keep (f : List (Point n) → Point n → Rat) :
    List (Point n) → List (Point n) → List (Point n)
  | _,[] => []
  | Q,y::P => if f (Q++P) y<1 then y::keep f (y::Q) P else keep f (y::Q) P

theorem subset (f : List (Point n) → Point n → Rat) (P Q : List (Point n)) :
    ∀ y∈keep f Q P, y∈P := by
  induction P generalizing Q with
  | nil => intro _ h; cases h
  | cons z P ih =>
    intro y h
    rw [keep] at h
    split at h
    · rcases List.mem_cons.mp h with a|a
      · rw [a]; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih (z::Q) y a)
    exact List.mem_cons_of_mem _ (ih (z::Q) y h)

end Ternary.SorrelPrescribe
