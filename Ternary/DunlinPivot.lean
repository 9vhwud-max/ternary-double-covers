import Ternary.DunlinLift

/-! The rank-three price needed to separate the small residue in dimension eight. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

set_option maxHeartbeats 2800000 in
theorem pivot7 {L : List (Box 7)} (h : Double L) :
    886≤97*C L 0+66*C L 1+36*C L 2+8*C L 3 := by
  have r := near h
  have n := Hazel.pair_price (by decide) h
  have p := Hazel.mod32 h
  have q := Hazel.base_price h
  by_cases a : C L 0=0
  · have s : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ 9≤C L 1 := by omega
    rcases s with b|b|b|b
    · have u := Nuthatch.small (by decide) h a b
      by_cases c : C L 2=12
      · have := Ibis.seven h a b c; omega
      omega
    · have := five_lines h a b
      by_cases k : C L 2=11
      · omega
      have e : 13≤C L 2 := by omega
      clear p; omega
    · have := Avocet.seven (by decide) h a b; omega
    · by_cases k : C L 1=9
      · have l : C L 2=1 ∨ 3≤C L 2 := by omega
        rcases l with m|m
        · omega
        clear p; omega
      have l : 11≤C L 1 := by omega
      clear p; omega
  by_cases w : C L 0=2
  · have s : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases s with b|b|b|b
    · have := (Skylark.two_points (by decide) h w b).2.1 (by decide); omega
    · have := Avocet.two_two h w b; omega
    · have := Avocet.two_four (by decide) h w b; omega
    · by_cases k : C L 1=6
      · by_cases l : C L 2=0
        · omega
        have e : 2≤C L 2 := by omega
        clear p; omega
      have l : 8≤C L 1 := by omega
      clear p; omega
  by_cases z : C L 0=4
  · by_cases b : C L 1=1
    · have := Avocet.four_one h z b; omega
    omega
  omega

end Ternary.Dunlin
