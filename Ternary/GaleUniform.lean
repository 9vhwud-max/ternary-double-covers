import Ternary.GaleGlobal
import Ternary.GaleTie

/-! Combining the two dimension regimes, without a limiting argument. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 2000000
variable {d : Nat} {A M : List (Box (d+3))}

theorem uniform (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) :
    555*2^d ≤ 71*(A.length+M.length) := by
  by_cases c : d ≤ 13
  · have a := gain lo h p
    have b := Nat.mul_le_mul_right (2^d) c
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 15*d+18 by omega)
    have q := Nat.mul_le_mul_left 71 a
    grind
  have a := varianceBound lo h p 6
  have b := Nat.mul_le_mul_right (2^d) (show 14 ≤ d by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 96*d by omega)
  have q := Nat.mul_le_mul_left 71 a
  grind

theorem notRelaxed (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) :
    39*2^d < 5*(A.length+M.length) := by
  have := uniform lo h p
  have := Nat.two_pow_pos d
  omega

theorem exactObstruction (h : Mixed A M) (p : Pairs A)
    (support : ∀ x, (core A M x = 7 ∧ Gale.fee M x = 12) ∨
      (core A M x = 9 ∧ Gale.fee M x = 9)) :
    2^(d+3) ≤ A.length + M.length :=
  tightPrice h p fun x => by have := support x;omega

end Ternary.Gale
