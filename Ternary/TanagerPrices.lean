import Ternary.TanagerDataZero

/-! The joint tariff for all seven-dimensional covers. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem twoPoints (h : Double L) (a : C L 0=2) :
    Paid 2 (C L 1) (C L 2) (C L 3) (index L) := by
  have d := data h; rw [a] at d
  have x := d.ab
  have y : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ C L 1=6 ∨ 8≤C L 1 := by omega
  rcases y with b|b|b|b|b
  · rw [b] at d ⊢
    have := Hazel.pair_price (by decide) h
    have := (Skylark.two_points (by decide) h a b).2.1 (by decide)
    exact twoNil d (by omega) (by omega)
  · rw [b] at d ⊢
    have := Avocet.two_two h a b
    have r := (edge7 h).2.2.1 a b
    unfold budget at r
    exact twoAt2 d (by omega) (by omega)
  · rw [b] at d ⊢
    have := Avocet.two_four (by decide) h a b
    have r := (edge7 h).2.2.2 a b
    unfold budget at r
    exact twoAt4 d (by omega) (by omega)
  · rw [b] at d ⊢
    exact twoAt6 d
  · apply d.safe <;> omega

theorem paid7 (h : Double L) :
    Paid (C L 0) (C L 1) (C L 2) (C L 3) (index L) := by
  have d := data h
  have := d.ab
  have y : C L 0=0 ∨ C L 0=2 ∨ C L 0=4 ∨ C L 0=6 ∨ 8≤C L 0 := by omega
  rcases y with a|a|a|a|a
  · rw [a]; exact noPoints h a
  · rw [a]; exact twoPoints h a
  · have s : C L 1=1 ∨ C L 1=3 ∨ 5≤C L 1 := by omega
    rcases s with b|b|b
    · have := Avocet.four_one h a b
      apply d.safe <;> omega
    · rw [a,b] at d ⊢
      exact fourAt3 d
    · apply d.safe <;> omega
  · by_cases b : C L 1=0
    · rw [a,b] at d ⊢
      exact sixNil d
    apply d.safe <;> omega
  · apply d.safe <;> omega

end Ternary.Tanager
