import Ternary.EgretThin

/-! No thin profile at the next depth or with no points. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
variable {A : List (Box 6)} {z : Nat}

theorem Thin.high (u : Thin A 1) : False := by
  have h := u.bound
  have y := u.even
  have l := u.low
  have a : C A 0=2 ∧ C A 1=0 := by
    have m := u.ab; have := u.abc
    have u1 : 41*C A 0+86*C A 1≤250 := by omega
    have e : 2≤C A 0 := by omega
    have w : C A 0=2 ∨ C A 0=4 ∨ C A 0=6 := by omega
    rcases w with w|w|w
    · omega
    · have f : C A 1=1 := by omega
      omega
    · have f : C A 1=0 ∧ C A 2=0 := by omega
      omega
  obtain ⟨a,b⟩ := a
  have v := u.short
  have t := u.top
  have m := u.abc
  have w := u.res
  have p := (Skylark.six u.double a b).1
  have d : C A 2=12 ∨ C A 2=14 := by omega
  rcases d with c|c
  · have k : C A 3=20 := by omega
    have := Ouzel.two u.double a b c k
    have := u.level
    omega
  · omega

theorem Thin.empty (u : Thin A 0) (a : C A 0=0) : False := by
  have g := u.bound
  have r := u.ab
  have q := u.low
  have b : C A 1=3 ∨ C A 1=5 ∨ C A 1=7 := by omega
  have y := u.even
  have m := u.abc
  have i := u.up
  have l := u.short
  rcases b with b|b|b
  · have e : C A 2=15 ∨ C A 2=17 := by omega
    have := u.top
    have := u.res
    rcases e with c|c
    · have := (Magpie.six u.double a b).2 c; omega
    · have := heavy_pair u.double a b; omega
  · have e : C A 2=8 ∨ C A 2=10 := by omega
    rcases e with c|c
    · have := u.top; have := Egret.raise u.double a b c; omega
    · have := (Petrel.at_ten u.double a b c).1; omega
  have := Avocet.seven (by decide) u.double a b
  omega

end Ternary.Egret
