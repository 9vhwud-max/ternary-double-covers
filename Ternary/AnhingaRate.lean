import Ternary.AnhingaScale

namespace Ternary.Anhinga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}

/-! General conversion for local certificates using all mark diameters. -/

section
variable {A B C E : Nat} {I : List (Fin d)}
open Kiskadee (direct linear)
def residual (C E a : Nat) := E*(2*a+1)+4*C*scale a

theorem blend_price {u s m x a : Nat}
    (hp : A*s≤B*u*m+(2*C)*x+E*m)
    (hb : 2*(2*a+1)*x≤u*m+4*scale a*m) :
    direct A a*s≤linear B C a*(u*m)+residual C E a*m := by
  have e := Nat.mul_le_mul_left (2*a+1) hp
  have ec := Nat.mul_le_mul_left C hb
  unfold direct linear residual
  grind

variable (pr : Local A B C E)
include pr

theorem panel_price (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat}
    (ha : 1≤a) (hi : I.Nodup) (c : Window d) :
    direct A a*panel P Q I c (useAt L (core L I c)) ≤
      linear B C a*((core L I c).length*panel P Q I c (countAt L))+
      residual C E a*panel P Q I c (countAt L) :=
  blend_price (panel_estimate pr P hq h hi c) (pay P Q h ha hi c)

theorem point_panel (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) (c : Window d) :
    direct A a * panel P Q I c (meter L I) ≤
      linear B C a * panel P Q I c (priceAt L I) + residual C E a * panel P Q I c (countAt L) := by
  have he := panel_price pr P hq h ha hi c
  have hr : (core L I c).length*panel P Q I c (countAt L) ≤
      panel P Q I c (priceAt L I) := by
    rw [←panel_mul]
    apply panel_le
    intro v hv
    rw [←core_eq L hv]
    exact rank_bill L I v
  have hm : panel P Q I c (meter L I) = panel P Q I c (useAt L (core L I c)) := by
    unfold panel
    apply congrArg
    funext v
    by_cases hv : shares I c v
    · rw [meter,core_eq L hv,useAt]
    · simp [gate,hv]
  rw [hm]
  exact Nat.le_trans he (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)

theorem aggregate (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) :
    direct A a*census P Q (meter L I) ≤
      linear B C a*census P Q (priceAt L I) + residual C E a*census P Q (countAt L) := by
  have ht := census_mono 1 1 (point_panel pr P hq h ha hi)
  simp only [census_mul,census_add,panels P Q hi] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^I.length from Nat.pow_pos (by decide))
  grind

theorem certified (h : Double L) {a : Nat} (ha : 1≤a) :
    Zosterops.Rate L (direct A a) (linear B C a) (residual C E a) := by
  intro P Q hq I hi
  exact aggregate pr P hq h ha hi
end

end Ternary.Anhinga
