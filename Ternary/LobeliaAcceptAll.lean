import Ternary.LobeliaAcceptOne

/-! The unrestricted energy theorem on a three-axis grid. -/
namespace Ternary.LobeliaAccept
open Cycle Lift
set_option maxHeartbeats 17060000
set_option maxRecDepth 17066

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
open LobeliaCost
open LobeliaSorted
open LobeliaTest
open LobeliaShort
open LobeliaMiddle
open LobeliaTwins
open LobeliaPacked
open LobeliaThird
open LobeliaPoint
open LobeliaTail
open LobeliaEndgame
open LobeliaSortedAll
theorem rotate (F : Map3) : allSum (turn F) = allSum F := by
  have t : turn (turn (turn F))=F := rfl
  unfold allSum
  rw [t]
  omega

/-- The same cyclic inequality now covers all realizable integer
    arrays, whether sparse or heavy. -/
theorem all_grids {F : Map3} (h : Eider.Realized F) : 81*fund≤allSum F := by
  by_cases a : sideSum F<27*fund
  · exact one_short h a
  by_cases b : sideSum (turn F)<27*fund
  · rw [←rotate F]; exact one_short h.rotate b
  by_cases c : sideSum (turn (turn F))<27*fund
  · rw [←rotate F,←rotate (turn F)]; exact one_short h.rotate.rotate c
  unfold allSum
  omega

end Ternary.LobeliaAccept
