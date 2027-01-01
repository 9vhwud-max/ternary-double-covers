import Ternary.LobeliaMiddleFour

/-! Tests with two single-word sheets. -/
namespace Ternary.LobeliaMiddle
open Cycle Lift
set_option maxHeartbeats 16980000
set_option maxRecDepth 16986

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
set_option maxHeartbeats 380000000

theorem fee_111 : rangeFee 1 1 1=true := by decide +kernel
theorem fee_112 : rangeFee 1 1 2=true := by decide +kernel
theorem fee_113 : rangeFee 1 1 3=true := by decide +kernel
theorem fee_114 : rangeFee 1 1 4=true := by decide +kernel
theorem fee_115 : rangeFee 1 1 5=true := by decide +kernel
theorem fee_116 : rangeFee 1 1 6=true := by decide +kernel

end Ternary.LobeliaMiddle
