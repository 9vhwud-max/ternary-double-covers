import Ternary.BramblingFive

/-! The two prices improve the mixed five-dimensional rate to seventeen. -/
namespace Ternary.Brambling
open Lower Chart
set_option maxHeartbeats 2520000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem credit (h : Mixed A U) :
    30048+96*A.length + 384*C A 0 + 224*C A 1 + 94*C A 2 +
      96*C U 3 + 96*C U 4 ≤ 960*(A.length+U.length)+768*C U 5 := by
  have a := Nat.mul_le_mul_left 27 (Nat.le_of_eq (Kokako.mass5 h).symm)
  have b := Nat.mul_le_mul_left 16 (triangle h)
  have c := Nat.mul_le_mul_left 6 (price5 h)
  have e := Nat.mul_le_mul_left 12 (short5 h)
  have u := Nat.add_le_add (Nat.add_le_add a b) (Nat.add_le_add c (Nat.add_le_add e (tri5 h)))
  clear a b c e
  rw [Kokako.size5 A,Kokako.size5 U]
  omega

theorem debit (h : Mixed A U) :
    212496+1200*A.length + 2112*C U 5 +
      2172*C A 0 + 1000*C A 1 + 222*C A 2 + 456*C U 2 + 816*C U 3 ≤
        7104*(A.length+U.length) + 432*C A 5 := by
  have a := Nat.mul_le_mul_left 78 (Nat.le_of_eq (Kokako.mass5 h).symm)
  have b := Nat.mul_le_mul_left 28 (triangle h)
  have c := Nat.mul_le_mul_left 6 (price5 h)
  have e := Nat.mul_le_mul_left 12 (minus5 h)
  have u := Nat.add_le_add (Nat.add_le_add a b) (Nat.add_le_add c e)
  clear a b c e
  rw [Kokako.size5 A,Kokako.size5 U]
  omega

theorem level33 (h : Mixed A U) (n : A.length+U.length=33) :
    A.length≤17 ∧
    (A.length=17 → C A 0=0 ∧ C A 1=0 ∧ C A 2=0 ∧ C U 3=0 ∧ C U 4=0 ∧ C U 5=0) := by
  by_cases e : C U 5=0
  · have := credit h
    omega
  · have := debit h
    have := separate h e
    omega

theorem rate17 (h : Mixed A U) :
    17*32 + A.length ≤ 17*(A.length+U.length) := by
  have := level33 h
  have := Kokako.tight h
  omega

end Ternary.Brambling
