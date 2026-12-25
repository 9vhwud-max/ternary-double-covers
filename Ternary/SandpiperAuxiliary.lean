import Ternary.SandpiperEight

/-! A complementary low-rank price for nine axes. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

set_option maxHeartbeats 2800000 in
theorem auxiliary {L : List (Box 9)} (h : Double L) :
    2258≤241*C L 0+166*C L 1+68*C L 2+12*C L 3 := by
  have r := Hazel.lift_four (d:=8) (a:=24) (b:=18) (c:=6) (t:=0) (m:=144) h
    (fun _ h => by have := Avocet.even_price (by decide) (by decide) h; omega)
  have n := Hazel.pair_price (by decide) h
  have p := Hazel.mod32 h
  have q := Hazel.base_price h
  by_cases a : C L 0=0
  · have s : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ 9≤C L 1 := by omega
    rcases s with b|b|b|b
    · have u := Martin.nine h a b
      have e : C L 2=16 ∨ C L 2=18 ∨ C L 2=20 ∨ 22≤C L 2 := by omega
      rcases e with c|c|c|c
      · have := Ibis.nine h a b c; omega
      · have := Magpie.nine h a b c; omega
      · omega
      · omega
    · have := five_lines h a b; omega
    · have := Avocet.seven (by decide) h a b; omega
    · by_cases t : C L 1=9
      · by_cases c : C L 2=1
        · omega
        have g : 2≤C L 2 := by omega
        clear p; omega
      clear p; omega
  by_cases w : C L 0=2
  · have s : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases s with b|b|b|b
    · have := (Martin.two_nine h w b).1; omega
    · have := Avocet.two_two h w b; omega
    · have := Avocet.two_four (by decide) h w b; omega
    · by_cases t : C L 1=6
      · by_cases c : C L 2=0
        · omega
        clear p; omega
      clear p; omega
  by_cases z : C L 0=4
  · by_cases b : C L 1=1
    · have := Avocet.four_one h z b; omega
    have e : 3≤C L 1 := by omega
    by_cases l : C L 1=3
    · by_cases k : C L 2=0
      · omega
      clear p; omega
    clear p; omega
  have g : 6≤C L 0 := by omega
  clear p; omega

end Ternary.Sandpiper
