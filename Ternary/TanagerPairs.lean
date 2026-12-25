import Ternary.TanagerSix

/-! A pair price with a twelve-unit bonus at point count two modulo four. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

def edgeFee (A : List (Box 6)) := 33*C A 0+22*C A 1+12*C A 2

theorem edge6 (h : Double A) :
    C A 0%2=0 ∧ 198≤edgeFee A ∧ (C A 0%4=2 → 210≤edgeFee A) := by
  unfold edgeFee
  have m := mod32 h
  have r := Hazel.base_price h
  have v := Avocet.even_price (by decide) (by decide) h
  refine ⟨by omega,?_⟩
  by_cases hi : 210≤33*C A 0+22*C A 1+12*C A 2
  · omega
  have a : C A 0=0 ∨ C A 0=2 ∨ C A 0=4 ∨ C A 0=6 := by omega
  rcases a with a|a|a|a
  · have b : C A 1=3 ∨ C A 1=5 ∨ C A 1=7 ∨ C A 1=9 := by omega
    rcases b with b|b|b|b
    · omega
    · have := five_lines h a b; omega
    · have := Avocet.seven (by decide) h a b; omega
    · omega
  · have b : C A 1=0 ∨ C A 1=2 ∨ C A 1=4 ∨ C A 1=6 := by omega
    rcases b with b|b|b|b
    · omega
    · have := Avocet.two_two h a b; omega
    · have := Avocet.two_four (by decide) h a b; omega
    · omega
  · by_cases b : C A 1=1
    · have := Avocet.four_one h a b; omega
    omega
  have : C A 1=0 := by omega
  have : 1≤C A 2 := by omega
  omega

end Ternary.Tanager
