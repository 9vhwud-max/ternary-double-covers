import Ternary.RanunculusSignsSum

/-! The exact signed equation on one retained column. -/
namespace Ternary.RanunculusLine
open Cycle Lift
set_option maxHeartbeats 24570000
set_option maxRecDepth 24576

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
open RanunculusSigns
def FullLine (X : List α) (s : α → Side) (f : α → Int) :=
  ∀ i, zsum X (fun a => readAt (s a) (f a) i) = 2

theorem anyNecessary (h : 0 < zsum X f) : 1 ≤ countPos X f := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ a ∈ X, f a ≤ 0 := by
    intro a ha
    have ht : pos (f a) ≤ countPos X f := member_le ha (fun b => pos (f b))
    unfold pos at ht
    split at ht <;> omega
  have hh := zsum_le hall
  have hz : zsum X (fun _ => 0) = 0 := by
    clear h hn hall hh
    induction X with
    | nil => rfl
    | cons a X ih => rw [zsum_cons,ih,Int.add_zero]
  omega

theorem signNeeded (h : zsum X f = 2) : 1 ≤ countPos X f :=
  anyNecessary (by rw [h]; decide)

end Ternary.RanunculusLine
