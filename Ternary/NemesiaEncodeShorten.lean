import Ternary.NemesiaLabelWidth

/-! Restrict the matching condition to a sublist of used states. -/
namespace Ternary.NemesiaEncode
open Cycle Lift
set_option maxHeartbeats 20740000
set_option maxRecDepth 20746

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel

theorem shorten {B : α → Box d} (h : Matches Y Q B) (e : Z ⊆ Y) : Matches Z Q B := by
  induction d generalizing Q with
  | zero => exact h
  | succ d ih =>
    cases Q with
    | nil => exact False.elim h
    | cons q Q =>
      rw [Matches] at *
      exact ⟨fun z hz => h.1 z (e hz),ih h.2⟩

end Ternary.NemesiaEncode
