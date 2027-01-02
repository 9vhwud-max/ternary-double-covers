import Ternary.NemesiaPointTrace

/-! Translate the pointwise double-cover equation to the parameter model. -/
namespace Ternary.NemesiaPoint
open Cycle Lift
set_option maxHeartbeats 20760000
set_option maxRecDepth 20766

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord

theorem reflect {B : α → Box d} (h : Matches Y Q B)
    (e : Double (Y.map B)) : Grid 2 Q Y := by
  induction d generalizing Q Y with
  | zero =>
    rw [Matches] at h
    rw [h]
    change Y.length=2
    have w := e ()
    have c (Z : List α) : tally (Z.map B) ()=Z.length := by
      induction Z with
      | nil => rfl
      | cons a Z ih =>
        change 1+tally (Z.map B) ()=Z.length+1
        omega
    exact (c Y).symm.trans w
  | succ d ih =>
    cases Q with
    | nil => exact False.elim h
    | cons q Q =>
      rw [Grid,level]
      exact fun t => ih (shorten (suffix h) List.filter_sublist.subset) (tail h e t)

end Ternary.NemesiaPoint
