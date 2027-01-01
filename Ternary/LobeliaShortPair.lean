import Ternary.LobeliaShortZero

/-! Test a zero first sheet and a nontrivial middle sheet. -/
namespace Ternary.LobeliaShort
open Cycle Lift
set_option maxHeartbeats 16970000
set_option maxRecDepth 16976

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
set_option maxHeartbeats 380000000

theorem fee_022 : rangeFee 0 2 2=true := by decide +kernel
theorem fee_023 : rangeFee 0 2 3=true := by decide +kernel
theorem fee_024 : rangeFee 0 2 4=true := by decide +kernel
theorem fee_025 : rangeFee 0 2 5=true := by decide +kernel
theorem fee_026 : rangeFee 0 2 6=true := by decide +kernel
theorem fee_033 : rangeFee 0 3 3=true := by decide +kernel
theorem fee_034 : rangeFee 0 3 4=true := by decide +kernel
theorem fee_035 : rangeFee 0 3 5=true := by decide +kernel

end Ternary.LobeliaShort
