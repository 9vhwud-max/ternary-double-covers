import Ternary.DrakeSeven

/-! A residue obstruction at the former six-dimensional depth floor. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
/-- Two short combinations squeeze the sum 3a+2b into one residue. -/
theorem trap {a b c t e : Nat}
    (p : 648≤36*a+32*b+28*c+18*t)
    (q : 182≤14*a+10*b+6*c+3*t+e)
    (g : 2394≤45*a+50*b+52*c+48*t+32*e)
    (d : 129*a+98*b+68*c+40*t+16*e=2194) :
    a=0 ∧ b=9 ∧ c=0 ∧ t=20 := by
  let s := 3*a+2*b
  let z := 14*a+10*b+6*c+3*t+e-182
  have r : 95*a+62*b+28*c+8*t=718+16*z := by omega
  have u : 213*a+146*b+84*c+32*t≤1994 := by omega
  have l : 878+64*z ≤ 167*a+102*b+28*c := by omega
  have k : 711*a+430*b+140*c ≤ 3870+144*z := by omega
  have f : 14≤s ∧ s≤18 := by unfold s; omega
  have i : s=14 ∨ s=18 := by unfold s at *; omega
  rcases i with v|v
  · have n : a+2*c=12 ∧ z=0 := by unfold s at v; omega
    unfold s at v
    omega
  · unfold s at v
    have g₁ : a+2*c≤2 := by omega
    have g₂ : a+2*c=0 := by omega
    have g₃ : z=0 := by omega
    omega

theorem six_price {A : List (Box 6)} (h : Double A) :
    2226≤129*C A 0+98*C A 1+68*C A 2+40*C A 3+16*C A 4 := by
  apply Nat.le_of_not_lt
  intro l
  have D := Skylark.depth_identity h
  unfold Skylark.phi at D
  have q := rate6 h
  unfold rate at q
  have := Wigeon.second h
  obtain ⟨a,b,c,t⟩ := trap (Petrel.six h).1 q (Canary.section_price Canary.five h) (by omega)
  have := Myrtle.nine_six A h a b c
  omega

theorem six : Depth 6 24 := by
  intro A h
  change Skylark.W A+24≤10*A.length
  have := six_price h
  have D := Skylark.depth_identity h
  unfold Skylark.phi at D
  omega

end Ternary.Drake
