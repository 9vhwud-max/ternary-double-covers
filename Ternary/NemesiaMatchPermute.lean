import Ternary.NemesiaPointExact

/-! Reordering the box list preserves its multiplicities. -/
namespace Ternary.NemesiaMatch
open Cycle Lift
set_option maxHeartbeats 20770000
set_option maxRecDepth 20776

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint

theorem double_perm {L R : List (Box d)} (w : L.Perm R) (h : Double R) : Double L := by
  intro x
  apply Eq.trans _ (h x)
  clear h
  induction w with
  | nil => rfl
  | cons b _ ih =>
    unfold tally at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih]
  | swap a b L =>
    simp only [tally,List.map_cons,List.sum_cons]
    omega
  | trans _ _ ih ig => exact ih.trans ig

end Ternary.NemesiaMatch
