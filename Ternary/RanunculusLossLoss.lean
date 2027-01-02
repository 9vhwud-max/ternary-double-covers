import Ternary.RanunculusCapacityThree

/-! Track upper and lower coefficient counts. -/
namespace Ternary.RanunculusLoss
open Cycle Lift
set_option maxHeartbeats 24610000
set_option maxRecDepth 24616

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
open RanunculusSigns
open RanunculusLine
open RanunculusSmall
open RanunculusSpread
open RanunculusCapacity
theorem atLeastTwo (h : zsum X f = 2) (hl : ∀ a ∈ X, f a ≤ 1) :
    2 ≤ countPos X f := by
  have ht : ∀ a ∈ X, f a ≤ (pos (f a) : Int) := by
    intro a ha
    have := hl a ha
    unfold pos
    split <;> omega
  have hw := zsum_le ht
  rw [h,zsum_cast X (fun a => pos (f a))] at hw
  unfold countPos
  omega

theorem restrictUnit (s : α → Side) (hl : ∀ a ∈ X, f a ≤ 1) (i : Fin 3) :
    ∀ a ∈ X, rowAt s f i a ≤ 1 := by
  intro a ha
  have hh (b : Side) (v : Fin 3) : b.hit v = 0 ∨ b.hit v = 1 := by
    cases b <;> rename_i u <;> revert u v <;> decide
  have := hl a ha
  rcases hh (s a) i with u|u <;> simp [rowAt,readAt,u,this]

end Ternary.RanunculusLoss
