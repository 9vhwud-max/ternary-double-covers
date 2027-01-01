import Ternary.LobeliaPointSquare

/-! Compare all parity keys in the two-two-five case. -/
namespace Ternary.LobeliaTail
open Cycle Lift
set_option maxHeartbeats 17030000
set_option maxRecDepth 17036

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
set_option maxHeartbeats 400000000

theorem set_225_0 : splitPrice 2 2 5 11 0=true := by decide +kernel
theorem set_225_1 : splitPrice 2 2 5 11 1=true := by decide +kernel
theorem set_225_2 : splitPrice 2 2 5 11 2=true := by decide +kernel
theorem set_225_3 : splitPrice 2 2 5 11 3=true := by decide +kernel
theorem set_225_4 : splitPrice 2 2 5 11 4=true := by decide +kernel
theorem set_225_5 : splitPrice 2 2 5 11 5=true := by decide +kernel
theorem set_225_6 : splitPrice 2 2 5 11 6=true := by decide +kernel
theorem set_225_7 : splitPrice 2 2 5 11 7=true := by decide +kernel
theorem set_225_8 : splitPrice 2 2 5 11 8=true := by decide +kernel
theorem set_225_9 : splitPrice 2 2 5 11 9=true := by decide +kernel
theorem set_225_10 : splitPrice 2 2 5 11 10=true := by decide +kernel

theorem fee_225 : rangeFee 2 2 5=true := by
  apply collect_prices (r:=11) (by decide)
  rw [show List.range 11=[0,1,2,3,4,5,6,7,8,9,10] from rfl]
  simp only [List.all_cons,set_225_0,set_225_1,set_225_2,set_225_3,set_225_4,set_225_5,set_225_6,set_225_7,set_225_8,set_225_9,set_225_10]
  rfl

end Ternary.LobeliaTail
