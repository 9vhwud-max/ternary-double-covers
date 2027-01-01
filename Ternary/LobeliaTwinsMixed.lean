import Ternary.LobeliaMiddleSingle

/-! The mixed cases with lengths one and two. -/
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

theorem fee_122 : rangeFee 1 2 2=true := by decide +kernel
theorem fee_123 : rangeFee 1 2 3=true := by decide +kernel
theorem fee_124 : rangeFee 1 2 4=true := by decide +kernel
theorem fee_125 : rangeFee 1 2 5=true := by decide +kernel

end Ternary.LobeliaTwins
