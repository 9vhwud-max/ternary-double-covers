import Ternary.BitternBill

/-! A tilted six-dimensional price correcting the last exceptional row. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
/-- The one input required from the five-dimensional search. -/
def StrictFive := ∀ L : List (Box 5), Double L →
  266≤15*C L 0+14*C L 1+12*C L 2+8*C L 3

theorem section_price (v : StrictFive) {A : List (Box 6)} (h : Double A) :
    2394≤45*C A 0+50*C A 1+52*C A 2+48*C A 3+32*C A 4 := by
  have := Hazel.lift_four (d:=5) (a:=15) (b:=14) (c:=12) (t:=8) (m:=266) h v
  omega

theorem last_row (v : StrictFive) {A : List (Box 6)} (h : Double A) :
    rate A<182 ↔ C A 0=0 ∧ C A 1=7 ∧ C A 2=5 ∧ C A 3=16 ∧ C A 4=33 := by
  have := section_price v h
  rw [Bittern.remaining h]
  unfold Bittern.Seven
  omega

set_option maxHeartbeats 4000000 in
theorem positive_price {a b c t e : Nat}
    (ha : 0<a)
    (h : 108≤18*a+14*b+6*c)
    (p : 494≤51*a+38*b+20*c+8*t)
    (u : 2194≤129*a+98*b+68*c+40*t+16*e)
    (g : 2394≤45*a+50*b+52*c+48*t+32*e)
    (k : (a+2*b+4*c+8*t+16*e)%32=18) :
    731≤55*a+41*b+24*c+12*t+4*e := by
  apply Nat.le_of_not_lt; intro m
  have r : 87*a+10*b≤366 := by clear k; omega
  have z : a=2 ∨ a=4 := by omega
  have j : 40*a+28*b+8*c≤232 := by omega
  rcases z with z|z
  · subst a
    have jb : b=0 ∨ b=2 ∨ b=4 := by omega
    rcases jb with jb|jb|jb
    · have y : c=12 ∨ c=14 := by omega
      rcases y with y|y <;> omega
    · have y : c=9 := by omega
      omega
    · have y : c=4 := by omega
      omega
  · subst a
    have jb : b=1 := by omega
    omega

theorem tilted (v : StrictFive) {A : List (Box 6)} (h : Double A) :
    731≤55*C A 0+41*C A 1+24*C A 2+12*C A 3+4*C A 4 := by
  by_cases a : C A 0=0
  · have := Hazel.base_price h
    by_cases z : rate A<182
    · have := (last_row v h).mp z; omega
    unfold rate at z; omega
  exact positive_price (by omega) (Avocet.even_price (by decide) (by decide) h)
    (Wigeon.first h) (Wigeon.second h) (section_price v h) (Hazel.mod32 h)

def fee6 (v : StrictFive) : Quote 6 :=
  short 55 41 24 12 4 731 (fun _ h => tilted v h)

end Ternary.Canary
