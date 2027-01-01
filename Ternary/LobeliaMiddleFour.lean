import Ternary.LobeliaShortPair

/-! The last empty-sheet case below size nine. -/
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

def splitPrice (u v w r j : Nat) : Bool :=
  (List.range 16).all fun s => (cards u s).all fun a => !ready (readPage a) ||
    (cards v s).all fun b => !ready (combine (readPage a) (readPage b)) ||
      (cards w s).all fun c =>
        !(decide ((a+3*b+5*c)%r=j)) || testFee a b c

/-- Partition by encoded words, not by a claim about what their prices will be. -/
theorem collect_prices {u v w r : Nat} (hr : 0<r)
    (h : (List.range r).all (splitPrice u v w r)=true) : rangeFee u v w=true := by
  apply List.all_eq_true.mpr
  intro s hs
  apply List.all_eq_true.mpr
  intro a ha
  by_cases ea : ready (readPage a)=true
  case neg => simp [ea]
  simp only [ea,Bool.not_true,Bool.false_or]
  apply List.all_eq_true.mpr
  intro b hb
  by_cases eb : ready (combine (readPage a) (readPage b))=true
  case neg => simp [eb]
  simp only [eb,Bool.not_true,Bool.false_or]
  apply List.all_eq_true.mpr
  intro c hc
  have v0 := List.all_eq_true.mp h ((a+3*b+5*c)%r)
    (List.mem_range.mpr (Nat.mod_lt _ hr))
  have v1 := List.all_eq_true.mp v0 s hs
  have v2 := List.all_eq_true.mp v1 a ha
  simp only [ea,Bool.not_true,Bool.false_or] at v2
  have v3 := List.all_eq_true.mp v2 b hb
  simp only [eb,Bool.not_true,Bool.false_or] at v3
  simpa using List.all_eq_true.mp v3 c hc

theorem set_044_0 : splitPrice 0 4 4 7 0=true := by decide +kernel
theorem set_044_1 : splitPrice 0 4 4 7 1=true := by decide +kernel
theorem set_044_2 : splitPrice 0 4 4 7 2=true := by decide +kernel
theorem set_044_3 : splitPrice 0 4 4 7 3=true := by decide +kernel
theorem set_044_4 : splitPrice 0 4 4 7 4=true := by decide +kernel
theorem set_044_5 : splitPrice 0 4 4 7 5=true := by decide +kernel
theorem set_044_6 : splitPrice 0 4 4 7 6=true := by decide +kernel

theorem fee_044 : rangeFee 0 4 4=true := by
  apply collect_prices (r:=7) (by decide)
  rw [show List.range 7=[0,1,2,3,4,5,6] from rfl]
  simp only [List.all_cons,set_044_0,set_044_1,set_044_2,set_044_3,set_044_4,set_044_5,set_044_6]
  rfl

end Ternary.LobeliaMiddle
