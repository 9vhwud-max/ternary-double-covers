import Ternary.LobeliaTailLevel

/-! The last case with three distinct positive lengths. -/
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

theorem set_234_0 : splitPrice 2 3 4 11 0=true := by decide +kernel
theorem set_234_1 : splitPrice 2 3 4 11 1=true := by decide +kernel
theorem set_234_2 : splitPrice 2 3 4 11 2=true := by decide +kernel
theorem set_234_3 : splitPrice 2 3 4 11 3=true := by decide +kernel
theorem set_234_4 : splitPrice 2 3 4 11 4=true := by decide +kernel
theorem set_234_5 : splitPrice 2 3 4 11 5=true := by decide +kernel
theorem set_234_6 : splitPrice 2 3 4 11 6=true := by decide +kernel
theorem set_234_7 : splitPrice 2 3 4 11 7=true := by decide +kernel
theorem set_234_8 : splitPrice 2 3 4 11 8=true := by decide +kernel
theorem set_234_9 : splitPrice 2 3 4 11 9=true := by decide +kernel
theorem set_234_10 : splitPrice 2 3 4 11 10=true := by decide +kernel

theorem fee_234 : rangeFee 2 3 4=true := by
  apply collect_prices (r:=11) (by decide)
  rw [show List.range 11=[0,1,2,3,4,5,6,7,8,9,10] from rfl]
  simp only [List.all_cons,set_234_0,set_234_1,set_234_2,set_234_3,set_234_4,set_234_5,set_234_6,set_234_7,set_234_8,set_234_9,set_234_10]
  rfl

end Ternary.LobeliaTail
