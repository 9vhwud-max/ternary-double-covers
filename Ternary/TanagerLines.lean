import Ternary.TanagerDepth

/-! A price supported on the first three ranks. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem pair7 (h : Double L) :
    210≤39*C L 0+22*C L 1+12*C L 2 := by
  have := mod32 h
  have := Hazel.base_price h
  have := Hazel.pair_price (by decide) h
  by_cases a : C L 0=0
  · have e : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ C L 1=9 ∨ 11≤C L 1 := by omega
    rcases e with b|b|b|b|b
    · omega
    · have := five_lines h a b; omega
    · have := Avocet.seven (by decide) h a b; omega
    · omega
    · omega
  by_cases a2 : C L 0=2
  · have e : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases e with b|b|b|b
    · omega
    · have := Avocet.two_two h a2 b; omega
    · have := Avocet.two_four (by decide) h a2 b; omega
    · omega
  by_cases a4 : C L 0=4
  · by_cases b : C L 1=1
    · have := Avocet.four_one h a4 b; omega
    omega
  omega

end Ternary.Tanager
