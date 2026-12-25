import Ternary.OspreyBill

/-! Two universal six-dimensional rank prices, retaining four and five coefficients respectively. -/
namespace Ternary.Wigeon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
variable {L : List (Box 6)}

theorem first (h : Double L) :
    494≤51*C L 0+38*C L 1+20*C L 2+8*C L 3 := by
  have u := (Petrel.six h).1
  have z := Hazel.mod32 h
  have y := Avocet.even_price (by decide) (by decide) h
  have g := Hazel.base_price h
  by_cases a : C L 0=0
  · have q : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ 9≤C L 1 := by omega
    rcases q with b|b|b|b
    · have c : C L 2=11 ∨ C L 2=13 ∨ C L 2=15 ∨ 17≤C L 2 := by omega
      rcases c with e|e|e|e
      · have := Wagtail.six h a b e; omega
      · have := (Magpie.six h a b).1 e; omega
      · have := (Magpie.six h a b).2 e; omega
      · omega
    · have c : C L 2=8 ∨ C L 2=10 ∨ 12≤C L 2 := by omega
      rcases c with e|e|e
      · have := (Petrel.at_eight h a b e).1; omega
      · have := (Petrel.at_ten h a b e).1; omega
      · omega
    · have := Avocet.seven (by decide) h a b; omega
    · omega
  by_cases f : C L 0=2
  · have q : C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ 6≤C L 1 := by omega
    rcases q with b|b|b|b
    · have := (Skylark.six h f b).1; omega
    · have := Avocet.two_two h f b; omega
    · have := Avocet.two_four (by decide) h f b; omega
    · omega
  by_cases w : C L 0=4
  · by_cases p : C L 1=1
    · have := Avocet.four_one h w p; omega
    omega
  omega

theorem second (h : Double L) :
    2194≤129*C L 0+98*C L 1+68*C L 2+40*C L 3+16*C L 4 := by
  have g := Skylark.depth_identity h
  have := Osprey.depth h
  unfold Skylark.phi at g
  omega

end Ternary.Wigeon
