import Ternary.LobeliaThirdExtension

/-! Sharded comparison for lengths one, three and five. -/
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

theorem set_135_0 : splitPrice 1 3 5 7 0=true := by decide +kernel
theorem set_135_1 : splitPrice 1 3 5 7 1=true := by decide +kernel
theorem set_135_2 : splitPrice 1 3 5 7 2=true := by decide +kernel
theorem set_135_3 : splitPrice 1 3 5 7 3=true := by decide +kernel
theorem set_135_4 : splitPrice 1 3 5 7 4=true := by decide +kernel
theorem set_135_5 : splitPrice 1 3 5 7 5=true := by decide +kernel
theorem set_135_6 : splitPrice 1 3 5 7 6=true := by decide +kernel

theorem fee_135 : rangeFee 1 3 5=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_135_0,set_135_1,set_135_2,set_135_3,set_135_4,set_135_5,set_135_6]
  rfl

end Ternary.LobeliaPoint
