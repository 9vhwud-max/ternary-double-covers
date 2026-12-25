import Ternary.OuzelBurden

/-! A sharper six-dimensional price after the three exclusions. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

set_option maxHeartbeats 2000000 in
theorem floor6 {L : List (Box 6)} (h : Double L) :
    13342 ≤ 1143*C L 0+846*C L 1+476*C L 2+216*C L 3+48*C L 4 := by
  have p := first h
  have q := second h
  have f := Avocet.even_price (by decide) (by decide) h
  have g := Hazel.base_price h
  have r := Hazel.mod32 h
  apply Nat.le_of_not_lt; intro s
  have m : 9*C L 0+6*C L 1+2*C L 2 < 52 := by omega
  by_cases a : C L 0=0
  · have z : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 := by omega
    rcases z with b|b|b
    · have u : C L 2=11 ∨ C L 2=13 ∨ C L 2=15 := by omega
      rcases u with c|c|c
      · have := Wagtail.six h a b c
        by_cases t : C L 3=20
        · have := Ouzel.lines h a b c t; omega
        omega
      · have := (Magpie.six h a b).1 c; omega
      · have := (Magpie.six h a b).2 c; omega
    · omega
    · have := Avocet.seven (by decide) h a b; omega
  have x : C L 0=2 := by
    by_cases w : C L 0=4
    · have b : C L 1=1 := by omega
      have := Avocet.four_one h w b; omega
    omega
  by_cases b : C L 1=0
  · have u : 12≤C L 2 := by omega
    by_cases c : C L 2=12
    · by_cases t : C L 3=20
      · have := Ouzel.two h x b c t; omega
      omega
    omega
  have v : C L 1=2 ∨ C L 1=4 := by omega
  rcases v with v|v
  · have := Avocet.two_two h x v; omega
  · have := Avocet.two_four (by decide) h x v; omega

def high : Quote 6 := short 1143 846 476 216 48 13342 (fun _ h => floor6 h)

end Ternary.Sandpiper
