import Ternary.KiskadeeField

namespace Ternary.Kiskadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule
open Hornbill
open Skua

/-! From a local certificate with arbitrary coefficients to a panel. -/

section
/-- A local inequality on arbitrary invariant clean fields. The factor
two on C is convenient when paying for the light excess. -/
def Local (A B C E : Nat) : Prop :=
  ∀ {n : Nat} {W : List (Box n)} {I : List (Fin n)} (P : Field W I),
    A*P.sum (useAt W I) ≤ B*I.length*P.sum (countAt W)+
      (2*C)*P.sum (over W I)+E*P.sum (countAt W)

variable {A B C E : Nat}
variable {c : Window d} {I : List (Fin d)}

variable (pr : Local A B C E)
include pr

theorem stamped (h : Double L) (hn : J.Nodup)
    (hc : ∀ i∈J, Clean L J v i) :
    A*room J (useAt L J) v ≤ B*J.length*room J (countAt L) v+
      (2*C)*room J (over L J) v+E*room J (countAt L) v :=
  pr (grid h hn v hc)

theorem on_core (h : Double L) (hn : I.Nodup) (hv : shares I c v) :
    A*room (core L I c) (useAt L (core L I c)) v ≤
      B*(core L I c).length*room (core L I c) (countAt L) v+
      (2*C)*room (core L I c) (over L (core L I c)) v+
      E*room (core L I c) (countAt L) v := by
  apply stamped pr h (core_nodup L hn c)
  intro i hi w hw
  exact ((core_iff L I c i).mp hi).2 _ (hv.trans (hw.restrict (core_sub L I c)))

omit pr in
theorem scale_panel {P Q n S M X s m x : Nat} (hq : 0<Q)
    (h : A*S≤B*n*M+(2*C)*X+E*M)
    (e : Q^n*S=(P+3*Q)^n*s)
    (f : Q^n*M=(P+3*Q)^n*m)
    (g : Q^n*X=(P+3*Q)^n*x) :
    A*s≤B*n*m+(2*C)*x+E*m := by
  have a := Nat.mul_le_mul_left (Q^n) h
  apply Nat.le_of_mul_le_mul_left _ (show 0<(P+3*Q)^n from Nat.pow_pos (by omega))
  rw [Nat.mul_add,Nat.mul_add _ (B*n*m),Nat.mul_left_comm _ A,Nat.mul_left_comm _ (B*n),
    Nat.mul_left_comm _ (2*C),Nat.mul_left_comm _ E,←e,←f,←g]
  grind

theorem panel_estimate (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) (hn : I.Nodup)
    (c : Window d) :
    A*panel P Q I c (useAt L (core L I c)) ≤
      B*(core L I c).length*panel P Q I c (countAt L)+
      (2*C)*panel P Q I c (over L (core L I c))+E*panel P Q I c (countAt L) := by
  have hj := core_sub L I c
  have he := core_nodup L hn c
  have b := panel_le P Q I c (fun _ hv => on_core pr h hn hv)
  rw [panel_mul,panel_plus,panel_plus,panel_mul,panel_mul,panel_mul] at b
  exact scale_panel hq b
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.2))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).1))
    (bias_total P Q hj he (fun _ hv _ hi eq => by simp [over,(on_clean h hv hi eq).1]))
end

/-! Charging the light excess and summing over panels. -/

section
variable {A B C E : Nat} {I : List (Fin d)}

def direct (A a : Nat) := A*(2*a+1)
def linear (B C a : Nat) := B*(2*a+1)+C
def residual (C E a : Nat) := E*(2*a+1)+3*C*scale a

theorem blend_price {u s m x a : Nat}
    (hp : A*s≤B*u*m+(2*C)*x+E*m)
    (hb : 2*(2*a+1)*x≤u*m+3*scale a*m) :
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
  blend_price (panel_estimate pr P hq h hi c) (Hoatzin.budget_excess P Q h ha hi c)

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

end Ternary.Kiskadee
