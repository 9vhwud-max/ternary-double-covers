import Ternary.GaleTieMoment
import Ternary.GaleTieFace

/-! A joint lower bound from the covariance with the number of stars.
    The parameter y is integral and need not be optimized in Lean. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem combine (d y k v s e : Nat)
    (a : 12*d*v+2*s ≤ 2*d*k)
    (b : 117*v+e ≤ 15*k)
    (c : 6*y*d*k ≤ 24*y*s+(9*d+3*y*y)*v+2*y*d*e) :
    126*y*d*v ≤ 16*y*d*k+(3*d+y*y)*v := by
  have := Nat.mul_le_mul_left (12*y) a
  have := Nat.mul_le_mul_left (2*y*d) b
  grind

theorem varianceBound (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) (y : Nat) :
    126*y*d*2^d ≤ 16*y*d*(A.length+M.length)+(3*d+y*y)*2^d := by
  have a := faceBound lo h
  rw [Nat.mul_assoc (2*d)] at a
  have z := combine d y _ _ _ _ a (room lo h p) (centered h p y)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem beyond (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) (big : 9 ≤ d) :
    39*2^d < 5*(A.length+M.length) := by
  have f := varianceBound lo h p 5
  have g := Nat.mul_lt_mul_of_pos_right (show 25 < 3*d by omega) (Nat.two_pow_pos d)
  apply Nat.lt_of_mul_lt_mul_left (a:=16*d)
  grind

end Ternary.GaleTie
