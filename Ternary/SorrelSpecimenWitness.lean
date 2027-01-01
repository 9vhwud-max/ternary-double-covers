import Ternary.SorrelPrescribeDelete

/-! A retained position still sees the entire remaining sample. -/
namespace Ternary.SorrelSpecimen
open Cycle Lift
set_option maxHeartbeats 15340000
set_option maxRecDepth 15346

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
def Witness (f : List (Point n) → Point n → Rat) (y : Point n)
    (Q P : List (Point n)) :=
  ∃ I, f I y<1 ∧ (∀ z∈Q, z∈I) ∧ ∀ z∈P, z≠y → z∈I

theorem lift (s : Witness f y (z::Q) P) : Witness f y Q (z::P) := by
  obtain ⟨I,p,q,v⟩ := s
  refine ⟨I,p,fun w h => q w (List.mem_cons_of_mem _ h),?_⟩
  intro w h e
  rcases List.mem_cons.mp h with h|h
  · rw [h];exact q z List.mem_cons_self
  exact v w h e

end Ternary.SorrelSpecimen
