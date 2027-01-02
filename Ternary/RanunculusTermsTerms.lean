import Ternary.RanunculusTurnTable

/-! A sign product without a size restriction. -/
namespace Ternary.RanunculusTerms
open Cycle Lift
set_option maxHeartbeats 24550000
set_option maxRecDepth 24556

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
theorem product (z w : Int) :
    pos (z * w) = pos z * pos w + pos (-z) * pos (-w) := by
  rcases Int.lt_trichotomy 0 z with hz|hz|hz
  · rcases Int.lt_trichotomy 0 w with hw|hw|hw
    · have := Int.mul_pos hz hw
      unfold pos; repeat' first | omega | split
    · subst w; simp [pos]
    · have := Int.mul_neg_of_pos_of_neg hz hw
      unfold pos; repeat' first | omega | split
  · subst z; simp [pos]
  · rcases Int.lt_trichotomy 0 w with hw|hw|hw
    · have := Int.mul_neg_of_neg_of_pos hz hw
      unfold pos; repeat' first | omega | split
    · subst w; simp [pos]
    · have := Int.mul_pos_of_neg_of_neg hz hw
      unfold pos; repeat' first | omega | split

end Ternary.RanunculusTerms
