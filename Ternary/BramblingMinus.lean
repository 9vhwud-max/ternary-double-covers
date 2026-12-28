import Ternary.BramblingPlus

/-! A companion price with no full mask coefficient. -/
namespace Ternary.Brambling
open Lower Chart
set_option maxHeartbeats 2520000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem roof (a b c x v r : Nat)
    (l : 12=2*x+2*b+c+2*v) (m : a=0 → b≠1)
    (s : x+2*b+4*c+4*v+8*r=130) (p : a≤x) (t : a%2=0) :
    10*x+6*b+4*v ≤ 36+3*a ∨
      ((x=2 ∧ b=4 ∧ c=0 ∧ v=0) ∨ (x=4 ∧ b=1 ∧ c=0 ∧ v=1 ∧ 2≤a)) := by
  have y : x=0 ∨ x=2 ∨ x=4 ∨ x=6 := by omega
  rcases y with rfl|rfl|rfl|rfl
  · omega
  · by_cases q : b≤2 <;> omega
  · omega
  · omega

theorem last_step (t w y : Nat) (a : t+w+2*y=15)
    (b : 6*t+48*y≤168) : t+6*y≤23 := by
  by_cases v : y≤2 <;> omega

theorem minus_full (a b c t u v w y : Nat)
    (mass : a+2*b+4*c+8*t+2*u+4*v+8*w+16*y=130)
    (l : 12 ≤ 2*a+2*b+c+4*u+2*v)
    (p : 162 ≤ 9*a+12*b+13*c+9*t+18*u+18*v+12*w)
    (k : t+6*y≤24) (m : a=0 → b≠1) :
    888 ≤ 55*a+62*b+52*c+40*t+104*u+76*v+48*w+48*y := by
  by_cases e : 13≤2*a+2*b+c+4*u+2*v
  · omega
  have u0 : 2*(a+2*u)+2*b+c+2*v=12 := by omega
  have m0 := roof a b c (a+2*u) v (t+w+2*y)
    u0.symm m (by omega) (by omega) (by omega)
  have id : 55*a+62*b+52*c+40*t+104*u+76*v+48*w+48*y+
      (8*t+48*y+10*(a+2*u)+6*b+4*v)=1116+3*a := by omega
  rcases m0 with z|z|z
  · omega
  · have := last_step t w y (by omega) (by omega)
    omega
  · have := last_step t w y (by omega) (by omega)
    omega

theorem minus (h : Mixed A U) :
    888 ≤ 55*C A 0+62*C A 1+52*C A 2+40*C A 3+32*C A 4+
      (104*C U 0+76*C U 1+48*C U 2+48*C U 3) := by
  have z := mass4 h
  by_cases e : C U 4=0
  · have := plus h
    omega
  · have f := separate h e
    have t := third4 h
    have w := minus_full (C A 0) (C A 1) (C A 2) (C A 3)
      (C U 0) (C U 1) (C U 2) (C U 3)
      (by omega) (by have := Woodhen.price4 h; omega)
      (by have := third_price h; omega) (by omega) (no_single h)
    omega

end Ternary.Brambling
