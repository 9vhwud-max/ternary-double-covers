import Ternary.LobeliaTailUnequal

/-! Partition the three-three-three test into thirteen finite sublists. -/
namespace Ternary.LobeliaEndgame
open Cycle Lift
set_option maxHeartbeats 17040000
set_option maxRecDepth 17046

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
set_option maxHeartbeats 400000000

theorem set_333_0 : splitPrice 3 3 3 13 0=true := by decide +kernel
theorem set_333_1 : splitPrice 3 3 3 13 1=true := by decide +kernel
theorem set_333_2 : splitPrice 3 3 3 13 2=true := by decide +kernel
theorem set_333_3 : splitPrice 3 3 3 13 3=true := by decide +kernel
theorem set_333_4 : splitPrice 3 3 3 13 4=true := by decide +kernel
theorem set_333_5 : splitPrice 3 3 3 13 5=true := by decide +kernel
theorem set_333_6 : splitPrice 3 3 3 13 6=true := by decide +kernel
theorem set_333_7 : splitPrice 3 3 3 13 7=true := by decide +kernel
theorem set_333_8 : splitPrice 3 3 3 13 8=true := by decide +kernel
theorem set_333_9 : splitPrice 3 3 3 13 9=true := by decide +kernel
theorem set_333_10 : splitPrice 3 3 3 13 10=true := by decide +kernel
theorem set_333_11 : splitPrice 3 3 3 13 11=true := by decide +kernel
theorem set_333_12 : splitPrice 3 3 3 13 12=true := by decide +kernel

theorem fee_333 : rangeFee 3 3 3=true := by
  apply collect_prices (r:=13) (by decide)
  rw [show List.range 13=[0,1,2,3,4,5,6,7,8,9,10,11,12] from rfl]
  simp only [List.all_cons,set_333_0,set_333_1,set_333_2,set_333_3,set_333_4,set_333_5,set_333_6,set_333_7,set_333_8,set_333_9,set_333_10,set_333_11,set_333_12]
  rfl

end Ternary.LobeliaEndgame
