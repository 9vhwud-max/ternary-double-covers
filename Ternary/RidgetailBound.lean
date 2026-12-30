import Ternary.RidgetailSqueeze

/-! Eight-dimensional endpoint improvement using only the nonpoint condition. -/
namespace Ternary.Ridgetail
open Lower Chart
set_option maxHeartbeats 5700000
set_option maxRecDepth 5706

open Meadowlark Copperbird
open Joint hiding row
open Shama Redcap

theorem profile {L : List (Box 8)} (h : StarLit L) (m : L.length≤247) :
    Tests (C L 0) (C L 1) (C L 2) (C L 3) (C L 4) (C L 5) (C L 6) (C L 7) (C L 8) := by
  refine ⟨?_,layer2 h,layer3 h,layer4 h,layer5 h,layer6 h,layer7 h,?_,
    fun a => (eight_price h a).1⟩
  · rw [←widths_eight,widths]
    exact slice_price (b:=133) (fun _ => Chattybird.seven) h
  rw [count_eight]
  exact m

theorem eight {L : List (Box 8)} (h : StarLit L) : 248≤L.length := by
  apply Nat.le_of_not_lt
  intro m
  exact impossible (profile h (by omega))

end Ternary.Ridgetail
