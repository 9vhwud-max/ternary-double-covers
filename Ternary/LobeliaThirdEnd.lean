import Ternary.LobeliaPackedCorner

/-! Last eight-word grid test. -/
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

theorem set_233_0 : splitPrice 2 3 3 7 0=true := by decide +kernel
theorem set_233_1 : splitPrice 2 3 3 7 1=true := by decide +kernel
theorem set_233_2 : splitPrice 2 3 3 7 2=true := by decide +kernel
theorem set_233_3 : splitPrice 2 3 3 7 3=true := by decide +kernel
theorem set_233_4 : splitPrice 2 3 3 7 4=true := by decide +kernel
theorem set_233_5 : splitPrice 2 3 3 7 5=true := by decide +kernel
theorem set_233_6 : splitPrice 2 3 3 7 6=true := by decide +kernel

theorem fee_233 : rangeFee 2 3 3=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_233_0,set_233_1,set_233_2,set_233_3,set_233_4,set_233_5,set_233_6]
  rfl

end Ternary.LobeliaThird
