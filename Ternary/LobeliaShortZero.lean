import Ternary.LobeliaTestOrder

/-! Test zero or one word in the middle sheet. -/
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

theorem fee_000 : rangeFee 0 0 0=true := by decide +kernel
theorem fee_001 : rangeFee 0 0 1=true := by decide +kernel
theorem fee_002 : rangeFee 0 0 2=true := by decide +kernel
theorem fee_003 : rangeFee 0 0 3=true := by decide +kernel
theorem fee_004 : rangeFee 0 0 4=true := by decide +kernel
theorem fee_005 : rangeFee 0 0 5=true := by decide +kernel
theorem fee_006 : rangeFee 0 0 6=true := by decide +kernel
theorem fee_007 : rangeFee 0 0 7=true := by decide +kernel
theorem fee_008 : rangeFee 0 0 8=true := by decide +kernel
theorem fee_011 : rangeFee 0 1 1=true := by decide +kernel
theorem fee_012 : rangeFee 0 1 2=true := by decide +kernel
theorem fee_013 : rangeFee 0 1 3=true := by decide +kernel
theorem fee_014 : rangeFee 0 1 4=true := by decide +kernel
theorem fee_015 : rangeFee 0 1 5=true := by decide +kernel
theorem fee_016 : rangeFee 0 1 6=true := by decide +kernel
theorem fee_017 : rangeFee 0 1 7=true := by decide +kernel

end Ternary.LobeliaShort
