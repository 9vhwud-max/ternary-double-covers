import Ternary.LobeliaPointStep

/-! Equal largest sheet lengths in the one-four-four case. -/
namespace Ternary.LobeliaPoint
open Cycle Lift
set_option maxHeartbeats 17020000
set_option maxRecDepth 17026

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
set_option maxHeartbeats 400000000

theorem set_144_0 : splitPrice 1 4 4 7 0=true := by decide +kernel
theorem set_144_1 : splitPrice 1 4 4 7 1=true := by decide +kernel
theorem set_144_2 : splitPrice 1 4 4 7 2=true := by decide +kernel
theorem set_144_3 : splitPrice 1 4 4 7 3=true := by decide +kernel
theorem set_144_4 : splitPrice 1 4 4 7 4=true := by decide +kernel
theorem set_144_5 : splitPrice 1 4 4 7 5=true := by decide +kernel
theorem set_144_6 : splitPrice 1 4 4 7 6=true := by decide +kernel

theorem fee_144 : rangeFee 1 4 4=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_144_0,set_144_1,set_144_2,set_144_3,set_144_4,set_144_5,set_144_6]
  rfl

end Ternary.LobeliaPoint
