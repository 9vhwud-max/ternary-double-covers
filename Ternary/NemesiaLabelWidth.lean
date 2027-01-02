import Ternary.NemesiaLabelLink

/-! Matching uses exactly one trit column per box coordinate. -/
namespace Ternary.NemesiaLabel
open Cycle Lift
set_option maxHeartbeats 20730000
set_option maxRecDepth 20736

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}

theorem width {B : α → Box d} (h : Matches Y Q B) : Q.length=d := by
  induction d generalizing Q with
  | zero => rw [Matches] at h; rw [h]; rfl
  | succ d ih =>
    cases Q with
    | nil => exact False.elim h
    | cons q Q => rw [List.length_cons,ih (suffix h)]

end Ternary.NemesiaLabel
