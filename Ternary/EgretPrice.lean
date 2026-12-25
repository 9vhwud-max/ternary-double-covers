import Ternary.EgretUpper

/-! Positive point counts and the unconditional six-dimensional price. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {A : List (Box 6)} {z : Nat}

theorem Thin.two (u : Thin A 0) (a : C A 0=2) : False := by
  have r := u.ab
  have m := u.abc
  have t := u.top
  have q := middle u.double (.inl a)
  have cap : 690*C A 1+244*C A 2≤4320 := by omega
  have b : C A 1=0 ∨ C A 1=2 ∨ C A 1=4 := by omega
  have p := u.res
  rcases b with b|b|b
  · have := u.up
    have := u.floor
    have : C A 2=16 := by omega
    omega
  · have := Avocet.two_two u.double a b
    have : C A 2=11 := by omega
    omega
  · have := Avocet.two_four (by decide) u.double a b
    have : C A 2=6 := by omega
    omega

theorem Thin.many (u : Thin A 0) (a : 4≤C A 0) : False := by
  have r := u.ab
  have m := u.abc
  have t := u.top
  have p := (Petrel.six u.double).1
  have cap : 1341*C A 0+802*C A 1+308*C A 2≤8154 := by omega
  have g : C A 0=4 ∧ C A 1≤3 := by omega
  have := middle u.double (.inr g)
  have b : C A 1=1 := by omega
  have := Avocet.four_one u.double g.1 b
  omega

theorem charge (h : Double A) :
    4551≤298*C A 0+233*C A 1+144*C A 2+77*C A 3+28*C A 4 := by
  apply Nat.le_of_not_lt; intro l
  obtain ⟨z,u⟩ := thin h l
  have := u.small
  have nz : z=0 ∨ z=1 := by omega
  rcases nz with rfl|rfl
  · have := u.ab
    have x : C A 0=0 ∨ C A 0=2 ∨ 4≤C A 0 := by omega
    exact x.elim u.empty (fun w => w.elim u.two u.many)
  exact u.high

end Ternary.Egret
