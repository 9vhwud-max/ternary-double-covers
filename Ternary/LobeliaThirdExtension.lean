import Ternary.LobeliaThirdEnd

/-! First individual nine-word shape. -/
namespace Ternary.LobeliaThird
open Cycle Lift
set_option maxHeartbeats 17010000
set_option maxRecDepth 17016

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
set_option maxHeartbeats 380000000

theorem set_126_0 : splitPrice 1 2 6 7 0=true := by decide +kernel
theorem set_126_1 : splitPrice 1 2 6 7 1=true := by decide +kernel
theorem set_126_2 : splitPrice 1 2 6 7 2=true := by decide +kernel
theorem set_126_3 : splitPrice 1 2 6 7 3=true := by decide +kernel
theorem set_126_4 : splitPrice 1 2 6 7 4=true := by decide +kernel
theorem set_126_5 : splitPrice 1 2 6 7 5=true := by decide +kernel
theorem set_126_6 : splitPrice 1 2 6 7 6=true := by decide +kernel

theorem fee_126 : rangeFee 1 2 6=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_126_0,set_126_1,set_126_2,set_126_3,set_126_4,set_126_5,set_126_6]
  rfl

end Ternary.LobeliaThird
