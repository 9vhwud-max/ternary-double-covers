import Ternary.WaxbillLift

/-! Aggregated prices leave at most eleven ordinary occurrences at cost thirty-three. -/
namespace Ternary.Waxbill
open Lower Chart
set_option maxHeartbeats 2550000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem credit (h : Mixed A U) :
    36480+72*A.length + 372*C A 0 + 192*C A 1 + 58*C A 2 +
      24*C U 3 + 72*C U 4 ≤ 1128*(A.length+U.length) + 984*C U 5 := by
  have a := Nat.mul_le_mul_left 33 (Nat.le_of_eq (Kokako.mass5 h).symm)
  have b := Nat.mul_le_mul_left 2 (triangle h)
  have p := Nat.add_le_add a (Nat.add_le_add b (high5 h))
  clear a b
  rw [Kokako.size5 A,Kokako.size5 U]
  omega

theorem debit (h : Mixed A U) :
    88128+256*A.length + 999*C A 0 + 574*C A 1 + 240*C A 2 +
      320*C A 5 + 4032*C U 5 ≤ 2880*(A.length+U.length) := by
  have a := Nat.mul_le_mul_left 18 (Nat.le_of_eq (Kokako.mass5 h))
  have b := Nat.mul_le_mul_left 36 (triangle h)
  have p := Nat.add_le_add a (Nat.add_le_add b (under5 h))
  clear a b
  rw [Kokako.size5 A,Kokako.size5 U]
  omega

theorem level33 (h : Mixed A U) (n : A.length+U.length=33) :
    A.length≤11 ∧ (A.length=11 →
      C A 0+C A 1+C A 2+C A 5=0 ∧ C U 5=1) ∧
    (A.length=10 → C U 5=0 → C A 0+C A 1+C A 2+C U 4=0 ∧ C U 3≤1) := by
  have a := credit h
  have b := debit h
  by_cases k : C U 5=0 <;> omega

end Ternary.Waxbill
