import Ternary.Propagation

/-! Pair-support profiles, in binary mask order. Each half of a profile
corresponds to a choice at the last axis. -/
namespace Ternary.Support

abbrev P0 := Nat
abbrev P1 := P0 × P0
abbrev P2 := P1 × P1
abbrev P3 := P2 × P2
abbrev P4 := P3 × P3

def bound (a b x y z : Nat) : Prop :=
  x+y+z = a+2*b ∧ x ≤ a+b ∧ y ≤ a+b ∧ z ≤ a+b

def c20 (x : P2) := x.1.1

def c21 (x : P2) := x.1.2 + x.2.1

def c22 (x : P2) := x.2.2

def l200 (x : P2) : P1 := (x.1.1, x.2.1)

def l201 (x : P2) : P1 := (x.1.2, x.2.2)

def l210 (x : P2) : P1 := (x.1.1, x.1.2)

def l211 (x : P2) : P1 := (x.2.1, x.2.2)

def ok2 (x : P2) : Prop :=
  x.1.1 + 2*x.1.2 + 2*x.2.1 + 4*x.2.2 = 18 ∧
  6 ≤ x.1.1 + x.1.2 + x.2.1 + x.2.2 ∧
  (x.1.1 = 0 → x.1.2 ≠ 1 ∧ x.2.1 ≠ 1)

def flags2 (a b x y z : P2) : Prop :=
  bound a.1.1 b.1.1 x.1.1 y.1.1 z.1.1 ∧
  bound a.1.2 b.1.2 x.1.2 y.1.2 z.1.2 ∧
  bound a.2.1 b.2.1 x.2.1 y.2.1 z.2.1 ∧
  bound a.2.2 b.2.2 x.2.2 y.2.2 z.2.2

def projection3 (a b : P2) : Prop :=
  ∃ x y z, ok2 x ∧ ok2 y ∧ ok2 z ∧ flags2 a b x y z

def c30 (x : P3) := x.1.1.1

def c31 (x : P3) := x.1.1.2 + x.1.2.1 + x.2.1.1

def c32 (x : P3) := x.1.2.2 + x.2.1.2 + x.2.2.1

def c33 (x : P3) := x.2.2.2

def l300 (x : P3) : P2 := ((x.1.1.1, x.1.2.1), (x.2.1.1, x.2.2.1))

def l301 (x : P3) : P2 := ((x.1.1.2, x.1.2.2), (x.2.1.2, x.2.2.2))

def l310 (x : P3) : P2 := ((x.1.1.1, x.1.1.2), (x.2.1.1, x.2.1.2))

def l311 (x : P3) : P2 := ((x.1.2.1, x.1.2.2), (x.2.2.1, x.2.2.2))

def l320 (x : P3) : P2 := ((x.1.1.1, x.1.1.2), (x.1.2.1, x.1.2.2))

def l321 (x : P3) : P2 := ((x.2.1.1, x.2.1.2), (x.2.2.1, x.2.2.2))

def ok3 (x : P3) : Prop :=
  c30 x + 2*c31 x + 4*c32 x + 8*c33 x = 54 ∧
  11 ≤ c30 x + c31 x + c32 x + c33 x ∧
  54 ≤ 9*c30 x + 10*c31 x + 6*c32 x ∧
  6 ≤ 3*c30 x + 2*c31 x ∧
  projection3 (l300 x) (l301 x) ∧
  projection3 (l310 x) (l311 x) ∧
  projection3 (l320 x) (l321 x)

def flags3 (a b x y z : P3) : Prop :=
  bound a.1.1.1 b.1.1.1 x.1.1.1 y.1.1.1 z.1.1.1 ∧
  bound a.1.1.2 b.1.1.2 x.1.1.2 y.1.1.2 z.1.1.2 ∧
  bound a.1.2.1 b.1.2.1 x.1.2.1 y.1.2.1 z.1.2.1 ∧
  bound a.1.2.2 b.1.2.2 x.1.2.2 y.1.2.2 z.1.2.2 ∧
  bound a.2.1.1 b.2.1.1 x.2.1.1 y.2.1.1 z.2.1.1 ∧
  bound a.2.1.2 b.2.1.2 x.2.1.2 y.2.1.2 z.2.1.2 ∧
  bound a.2.2.1 b.2.2.1 x.2.2.1 y.2.2.1 z.2.2.1 ∧
  bound a.2.2.2 b.2.2.2 x.2.2.2 y.2.2.2 z.2.2.2

def projection4 (a b : P3) : Prop :=
  ∃ x y z, ok3 x ∧ ok3 y ∧ ok3 z ∧ flags3 a b x y z

def c40 (x : P4) := x.1.1.1.1

def c41 (x : P4) := x.1.1.1.2 + x.1.1.2.1 + x.1.2.1.1 + x.2.1.1.1

def c42 (x : P4) := x.1.1.2.2 + x.1.2.1.2 + x.1.2.2.1 + x.2.1.1.2 + x.2.1.2.1 + x.2.2.1.1

def c43 (x : P4) := x.1.2.2.2 + x.2.1.2.2 + x.2.2.1.2 + x.2.2.2.1

def c44 (x : P4) := x.2.2.2.2

def l400 (x : P4) : P3 := (((x.1.1.1.1, x.1.1.2.1), (x.1.2.1.1, x.1.2.2.1)), ((x.2.1.1.1, x.2.1.2.1), (x.2.2.1.1, x.2.2.2.1)))

def l401 (x : P4) : P3 := (((x.1.1.1.2, x.1.1.2.2), (x.1.2.1.2, x.1.2.2.2)), ((x.2.1.1.2, x.2.1.2.2), (x.2.2.1.2, x.2.2.2.2)))

def l410 (x : P4) : P3 := (((x.1.1.1.1, x.1.1.1.2), (x.1.2.1.1, x.1.2.1.2)), ((x.2.1.1.1, x.2.1.1.2), (x.2.2.1.1, x.2.2.1.2)))

def l411 (x : P4) : P3 := (((x.1.1.2.1, x.1.1.2.2), (x.1.2.2.1, x.1.2.2.2)), ((x.2.1.2.1, x.2.1.2.2), (x.2.2.2.1, x.2.2.2.2)))

def l420 (x : P4) : P3 := (((x.1.1.1.1, x.1.1.1.2), (x.1.1.2.1, x.1.1.2.2)), ((x.2.1.1.1, x.2.1.1.2), (x.2.1.2.1, x.2.1.2.2)))

def l421 (x : P4) : P3 := (((x.1.2.1.1, x.1.2.1.2), (x.1.2.2.1, x.1.2.2.2)), ((x.2.2.1.1, x.2.2.1.2), (x.2.2.2.1, x.2.2.2.2)))

def l430 (x : P4) : P3 := (((x.1.1.1.1, x.1.1.1.2), (x.1.1.2.1, x.1.1.2.2)), ((x.1.2.1.1, x.1.2.1.2), (x.1.2.2.1, x.1.2.2.2)))

def l431 (x : P4) : P3 := (((x.2.1.1.1, x.2.1.1.2), (x.2.1.2.1, x.2.1.2.2)), ((x.2.2.1.1, x.2.2.1.2), (x.2.2.2.1, x.2.2.2.2)))

def ok4 (x : P4) : Prop :=
  c40 x + 2*c41 x + 4*c42 x + 8*c43 x + 16*c44 x = 162 ∧
  c40 x + c41 x + c42 x + c43 x + c44 x = 21 ∧
  162 ≤ 9*c40 x + 12*c41 x + 13*c42 x + 9*c43 x ∧
  162 ≤ 9*c40 x + 12*c41 x + 12*c42 x + 10*c43 x ∧
  12 ≤ 2*c40 x + 2*c41 x + c42 x ∧
  6 ≤ 3*c40 x + 2*c41 x ∧
  projection4 (l400 x) (l401 x) ∧
  projection4 (l410 x) (l411 x) ∧
  projection4 (l420 x) (l421 x) ∧
  projection4 (l430 x) (l431 x)

end Ternary.Support
