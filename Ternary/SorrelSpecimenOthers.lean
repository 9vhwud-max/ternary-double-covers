import Ternary.SorrelSpecimenWitness

/-! Every other survivor remains in the test list. -/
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
theorem included (s : y∈keep f Q P) : Witness f y Q P := by
  induction P generalizing Q with
  | nil => cases s
  | cons z P ih =>
    rw [keep] at s
    split at s
    · rename_i h
      rcases List.mem_cons.mp s with e|e
      · subst y
        refine ⟨Q++P,h,fun _ w => List.mem_append.mpr (Or.inl w),?_⟩
        intro x w v
        exact List.mem_append.mpr (Or.inr ((List.mem_cons.mp w).resolve_left v))
      exact lift (ih e)
    exact lift (ih s)

theorem others (s : y∈keep f Q P) :
    ∃ I, f I y<1 ∧ ∀ z∈keep f Q P, z≠y → z∈I := by
  obtain ⟨I,p,_,t⟩ := included s
  exact ⟨I,p,fun z h => t z (SorrelPrescribe.subset _ _ _ _ h)⟩

end Ternary.SorrelSpecimen
