import Ternary.LobeliaSortedAllPick

/-! Restore the omitted-coordinate representation of a short side. -/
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
theorem one_short {F : Map3} (h : Eider.Realized F) (e : sideSum F<27*fund) :
    81*fund≤allSum F := by
  obtain ⟨α,l,u,v,w,hp⟩ := h
  exact redrawn (in_groups u v w hp) e

end Ternary.LobeliaAccept
