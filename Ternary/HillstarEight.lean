import Ternary.HillstarFour

/-! The rank pattern at eight ordinary boxes and the uniform four-axis slope. -/
namespace Ternary.Hillstar
open Lower Chart
set_option maxHeartbeats 2490000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix
variable {d : Nat} {S M : List (Box d)}

/-- Opposite coefficients of the full mask; all other mask ranks cancel. -/
theorem upperCredit {A U : List (Box 4)} (h : Mixed A U) :
    120*17+60*C A 0+37*C A 1+18*C A 2+6*C A 3 ≤
      120*(A.length+U.length+C U 4) := by
  have p := Nat.mul_le_mul_left 12 (second4 h)
  have q := Nat.mul_le_mul_left 10 (triangle h)
  have r := Nat.mul_le_mul_left 30 (Nat.le_of_eq (mass4 h).symm)
  have u := Nat.add_le_add p (Nat.add_le_add q r)
  clear p q r
  rw [size4 A,size4 U]
  omega

theorem lowerCredit {A U : List (Box 4)} (h : Mixed A U) :
    180*(15+C U 4)+90*C A 0+57*C A 1+28*C A 2+16*C A 3+20*C A 4 ≤
      180*(A.length+U.length) := by
  have w := mass4 h
  have i := first4 h
  have j := second4 h
  have k := third4 h
  have p := Nat.mul_le_mul_left 10 k
  have q := Nat.mul_le_mul_left 10 i
  have r := Nat.mul_le_mul_left 3 j
  have e := Nat.mul_le_mul_left 15 (Nat.le_of_eq w.symm)
  have u := Nat.add_le_add (Nat.add_le_add e q) (Nat.add_le_add p r)
  clear i j k p q r w e
  rw [size4 A,size4 U]
  omega

theorem floor4 {A U : List (Box 4)} (h : Mixed A U) (n : A.length+U.length≤16) :
    A.length=0 ∧ U.length=16 := by
  have j := upperCredit h
  have k := lowerCredit h
  have sa := size4 A
  omega

theorem octet {A U : List (Box 4)} (h : Mixed A U)
    (n : A.length+U.length≤17) (a : 8≤A.length) (z : C U 4≠0) : False := by
  have q := separate h z
  have sa := size4 A
  have su := size4 U
  have p := lowerCredit h
  have x : C U 4=1 ∧ C A 0=0 ∧ C A 1≤1 := by omega
  have y : C A 1=0 := by have := no_single h x.2.1; omega
  clear p
  have k := third4 h
  have i := first4 h
  have w := mass4 h
  have e : 1+2*C A 2+3*C U 0+2*C U 1 ≤ 4*C U 3 := by omega
  have t : 6*C U 3 ≤ 16+C A 2 := by omega
  clear k w sa su
  have l : 9*C U 0 + 6*C U 1 + 4*C A 2 ≤ 29 := by omega
  have r : 3 ≤ C U 0 := by omega
  have s : C A 2=0 := by omega
  omega

theorem eight {A U : List (Box 4)} (h : Mixed A U)
    (n : A.length+U.length≤17) (a : 8≤A.length) :
    A.length=8 ∧ C A 4=8 ∧ U.length=9 ∧ C U 0=1 ∧ C U 1=8 := by
  have z : C U 4=0 := Classical.byContradiction (octet h n a)
  have p := upperCredit h
  have x : C A 0=0 ∧ C A 1=0 ∧ C A 2=0 ∧ C A 3=0 := by omega
  have sa := size4 A
  have u : A.length=8 ∧ C A 4=8 ∧ U.length=9 := by
    have i := second4 h
    have su := size4 U
    omega
  have w := mass4 h
  have su := size4 U
  have i := second4 h
  have l := triangle h
  omega

theorem four {A U : List (Box 4)} (h : Mixed A U) :
    128+A.length ≤ 8*(A.length+U.length) := by
  have x := floor4 h
  have y := eight h
  have z := large4 h
  omega

end Ternary.Hillstar
