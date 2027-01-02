import Ternary.NemesiaEncodeSide

/-! Matching a list of proper boxes guarantees admissibility. -/
namespace Ternary.NemesiaWord
open Cycle Lift
set_option maxHeartbeats 20750000
set_option maxRecDepth 20756

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode

theorem proper {B : α → Box d} (h : Matches Y Q B) : Proper Q Y := by
  induction d generalizing Q with
  | zero =>
    rw [Matches] at h
    simp [h,Proper]
  | succ d ih =>
    cases Q with
    | nil => exact False.elim h
    | cons q Q =>
      rw [Matches] at h
      intro z hz r hr
      rcases List.mem_cons.mp hr with e | e
      · subst r
        unfold arity
        rw [←h.1 z hz 0,←h.1 z hz 1,←h.1 z hz 2]
        exact side_count _
      exact ih h.2 z hz r e

end Ternary.NemesiaWord
