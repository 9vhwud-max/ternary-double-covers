import Ternary.FrigatebirdCredit

/-! The upper budget at cost 34 with a full mask. -/
namespace Ternary.Laughingthrush
open Lower Chart
set_option maxHeartbeats 2570000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem tighter (h : Mixed A U) :
    88128+256*A.length + 1107*C A 0 + 646*C A 1 + 240*C A 2 +
      320*C A 5 + 4032*C U 5 + 216*C U 0 ≤ 2880*(A.length+U.length) + 216 := by
  have a := Nat.mul_le_mul_left 18 (Nat.le_of_eq (Kokako.mass5 h))
  have p := Nat.add_le_add a (Waxbill.under5 h)
  clear a
  rw [Kokako.size5 A,Kokako.size5 U]
  omega

theorem vanish (h : Mixed A U) (n : A.length+U.length=34)
    (s : 21≤A.length) (z : C U 5≠0) :
    C U 5=1 ∧ C A 0+C A 1+C A 2+C A 5=0 ∧ C U 0=1 := by
  have a := Waxbill.debit h
  have b := tighter h
  have v := congruence h
  have t := separate h z
  have k : C A 2≤1 ∧ C A 0=0 ∧ C A 1=0 := by omega
  have w (i : Fin 5) : Woodhen.D A 2 i=0 := by
    have := Takahe.square_direction h k.2.1 k.2.2 i
    have := Woodhen.degree_le A 2 i
    omega
  have := Woodhen.degree_sum A 2
  rw [show Woodhen.D A 2=fun _ => 0 from funext w,sumI_zero] at this
  omega

end Ternary.Laughingthrush
