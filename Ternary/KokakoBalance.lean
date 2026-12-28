import Ternary.KokakoPlanes

/-! Two linear combinations with opposite prices for a full mask. -/
namespace Ternary.Kokako
open Lower Chart
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem plus (h : Mixed A U) :
    18528 + 288*C A 0 + 184*C A 1 + 84*C A 2 + 48*C U 3 ≤
      576*(A.length+U.length+C U 5) := by
  have r := Nat.mul_le_mul_left 18 (Nat.le_of_eq (mass5 h).symm)
  have s := Nat.mul_le_mul_left 3 (first h)
  have t := Nat.mul_le_mul_left 10 (triangle h)
  have u := Nat.add_le_add (Nat.add_le_add r s) (Nat.add_le_add (second h) t)
  clear r s t
  rw [size5 A,size5 U]
  omega

theorem minus (h : Mixed A U) :
    20232 + 504*C U 5 + 189*C A 0 + 102*C A 1 + 39*C A 2 + 4*C A 3 + 17*C A 4 ≤
      648*(A.length+U.length) + 14*C A 5 := by
  have r := Nat.mul_le_mul_left 6 (Nat.le_of_eq (mass5 h).symm)
  have s := Nat.mul_le_mul_left 4 (first h)
  have t := Nat.mul_le_mul_left 4 (third h)
  have v := Nat.mul_le_mul_left 9 (slope4 h)
  have w := Nat.mul_le_mul_left 6 (triangle h)
  have u := Nat.add_le_add (Nat.add_le_add r s) (Nat.add_le_add (Nat.add_le_add t v) w)
  clear r s t v w
  rw [size5 A,size5 U]
  omega

theorem tight (h : Mixed A U) (n : A.length+U.length≤32) :
    A.length=0 ∧ U.length=32 ∧ C U 5=1 := by
  have p := plus h
  have m : C U 5 ≠ 0 := by omega
  have q := minus h
  have v := separate h m
  have r := size5 A
  omega

theorem floor (h : Mixed A U) : 32≤A.length+U.length := by
  have := tight h
  omega

theorem strict (h : Mixed A U) (s : A≠[]) : 33≤A.length+U.length := by
  have := tight h
  have z : A.length ≠ 0 := fun e => s (List.length_eq_zero_iff.mp e)
  omega

end Ternary.Kokako
