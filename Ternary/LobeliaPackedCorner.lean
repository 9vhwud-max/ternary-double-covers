import Ternary.LobeliaPackedThree

/-! The dense two-two-four case split by parity. -/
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

theorem set_224_0 : splitPrice 2 2 4 7 0=true := by decide +kernel
theorem set_224_1 : splitPrice 2 2 4 7 1=true := by decide +kernel
theorem set_224_2 : splitPrice 2 2 4 7 2=true := by decide +kernel
theorem set_224_3 : splitPrice 2 2 4 7 3=true := by decide +kernel
theorem set_224_4 : splitPrice 2 2 4 7 4=true := by decide +kernel
theorem set_224_5 : splitPrice 2 2 4 7 5=true := by decide +kernel
theorem set_224_6 : splitPrice 2 2 4 7 6=true := by decide +kernel

theorem fee_224 : rangeFee 2 2 4=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_224_0,set_224_1,set_224_2,set_224_3,set_224_4,set_224_5,set_224_6]
  rfl

end Ternary.LobeliaPacked
