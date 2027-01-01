import Ternary.LobeliaTwinsSplit

/-! Two equal sheets of length two. -/
namespace Ternary.LobeliaPacked
open Cycle Lift
set_option maxHeartbeats 17000000
set_option maxRecDepth 17006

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
set_option maxHeartbeats 380000000

theorem fee_222 : rangeFee 2 2 2=true := by decide +kernel
theorem fee_223 : rangeFee 2 2 3=true := by decide +kernel

end Ternary.LobeliaPacked
