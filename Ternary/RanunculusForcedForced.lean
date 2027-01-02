import Ternary.RanunculusPriceFive

/-! Delete one occurrence without identifying duplicates. -/
namespace Ternary.RanunculusForced
open Cycle Lift
set_option maxHeartbeats 24710000
set_option maxRecDepth 24716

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
open RanunculusLoss
open RanunculusBill
open RanunculusSingle
open RanunculusConvert
open RanunculusData
open RanunculusRows
open RanunculusSum
open RanunculusNarrow
open RanunculusPair
open RanunculusPrice
theorem remove {a : α} (ha : a ∈ X) :
    ∃ Y : List α, (∀ g : α → Int, zsum X g = g a + zsum Y g) ∧
      ∀ g : α → Int, countPos X g = pos (g a) + countPos Y g := by
  induction X with
  | nil => contradiction
  | cons b X ih =>
    rcases List.mem_cons.mp ha with e|h
    · subst b
      exact ⟨X,fun g => zsum_cons X a g,fun g => by rw [countPos,total_cons]; rfl⟩
    obtain ⟨Y,hy,hc⟩ := ih h
    refine ⟨b :: Y,?_,?_⟩
    · intro g; rw [zsum_cons,zsum_cons,hy]; omega
    intro g
    unfold countPos at *
    simp only [total_cons,hc]
    omega

end Ternary.RanunculusForced
