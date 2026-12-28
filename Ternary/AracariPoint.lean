import Ternary.AracariFloor

/-! A four-axis equality section has exactly one point mask. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem point (h : Mixed A U) (s : C A 0+C A 1=0) (q :
    55*C A 0+62*C A 1+52*C A 2+40*C A 3+32*C A 4 +
      (104*C U 0+76*C U 1+48*C U 2+48*C U 3) = 888) : C U 0=1 := by
  have p := mass4 h
  have t := triangle h
  have l := Woodhen.price4 h
  have v := Brambling.third_price h
  by_cases e : C U 4=0
  · omega
  · have g := separate h e
    have k := third4 h
    have m : 2*C A 0+2*C A 1+C A 2+4*C U 0+2*C U 1≤12 := by omega
    have u := congruence h
    by_cases x : C U 0=3 <;> omega

theorem cap4 (h : Mixed A U) : C A 4 + 9*C U 4 ≤ 9 := by
  have t := third4 h
  have g := separate h
  omega

end Ternary.Aracari
