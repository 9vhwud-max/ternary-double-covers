import Ternary.LobeliaTwinsMixed

/-! The remaining length-one cases through size eight. -/
namespace Ternary.LobeliaTwins
open Cycle Lift
set_option maxHeartbeats 16990000
set_option maxRecDepth 16996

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
set_option maxHeartbeats 380000000

theorem fee_133 : rangeFee 1 3 3=true := by decide +kernel
theorem set_134_0 : splitPrice 1 3 4 7 0=true := by decide +kernel
theorem set_134_1 : splitPrice 1 3 4 7 1=true := by decide +kernel
theorem set_134_2 : splitPrice 1 3 4 7 2=true := by decide +kernel
theorem set_134_3 : splitPrice 1 3 4 7 3=true := by decide +kernel
theorem set_134_4 : splitPrice 1 3 4 7 4=true := by decide +kernel
theorem set_134_5 : splitPrice 1 3 4 7 5=true := by decide +kernel
theorem set_134_6 : splitPrice 1 3 4 7 6=true := by decide +kernel

theorem fee_134 : rangeFee 1 3 4=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_134_0,set_134_1,set_134_2,set_134_3,set_134_4,set_134_5,set_134_6]
  rfl

end Ternary.LobeliaTwins
