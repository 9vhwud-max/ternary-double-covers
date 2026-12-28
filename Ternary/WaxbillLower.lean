import Ternary.WaxbillRim

/-! The price complementary to the zero full-rank one. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 4)}

theorem lower (h : Mixed A U) :
    6444 ≤ 307*C A 0+350*C A 1+352*C A 2+328*C A 3+288*C A 4+
      (540*C U 0+468*C U 1+384*C U 2+432*C U 3) := by
  have v := mass4 h
  have y := triangle h
  have d := Woodhen.price4 h
  have j := Brambling.third_price h
  by_cases e : C U 4=0
  · have a := Nat.mul_le_mul_left 54 (Nat.le_of_eq v.symm)
    have b := Nat.mul_le_mul_left 52 j
    have c := Nat.mul_le_mul_left 25 y
    have t := Nat.mul_le_mul_left 54 d
    have p := Nat.add_le_add (Nat.add_le_add a b) (Nat.add_le_add c (Nat.add_le_add t (upper h)))
    clear a b c t j y d v
    omega
  have r := separate h e
  have k := third4 h
  have t := Yarrow.first_three (expand h)
  simp only [Hillstar.add] at t
  have := full (C A 0) (C A 1) (C A 2) (C A 3) (C U 0) (C U 1) (C U 2) (C U 3)
    (by omega) (by omega) (by omega) (no_single h) (by omega) (by omega) (by omega)
  omega

end Ternary.Waxbill
