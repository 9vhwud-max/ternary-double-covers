import Ternary.HoatzinField

namespace Ternary.Hoatzin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule Skua

/-! Scaling the grid inequality on every panel. -/

section
variable {c : Window d} {I : List (Fin d)}

theorem stamped (h : Double L) (hn : J.Nodup)
    (hc : ∀ i∈J, Clean L J v i) :
    2084*room J (useAt L J) v ≤ 1037*J.length*room J (countAt L) v+
      2426*room J (over L J) v+794*room J (countAt L) v :=
  grid_estimate (grid h hn v hc)

theorem on_core (h : Double L) (hn : I.Nodup) (hv : shares I c v) :
    2084*room (core L I c) (useAt L (core L I c)) v ≤
      1037*(core L I c).length*room (core L I c) (countAt L) v+
      2426*room (core L I c) (over L (core L I c)) v+
      794*room (core L I c) (countAt L) v := by
  apply stamped h (core_nodup L hn c)
  intro i hi w hw
  exact ((core_iff L I c i).mp hi).2 _ (hv.trans (hw.restrict (core_sub L I c)))

theorem scale_panel {P Q n S M X s m x : Nat} (hq : 0<Q)
    (h : 2084*S≤1037*n*M+2426*X+794*M)
    (e : Q^n*S=(P+3*Q)^n*s)
    (f : Q^n*M=(P+3*Q)^n*m)
    (g : Q^n*X=(P+3*Q)^n*x) :
    2084*s≤1037*n*m+2426*x+794*m := by
  have a := Nat.mul_le_mul_left (Q^n) h
  apply Nat.le_of_mul_le_mul_left _ (show 0<(P+3*Q)^n from Nat.pow_pos (by omega))
  rw [Nat.mul_add,Nat.mul_add _ (1037*n*m),Nat.mul_left_comm _ 2084,Nat.mul_left_comm _ (1037*n),
    Nat.mul_left_comm _ 2426,Nat.mul_left_comm _ 794,←e,←f,←g]
  grind

theorem panel_estimate (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) (hn : I.Nodup)
    (c : Window d) :
    2084*panel P Q I c (useAt L (core L I c)) ≤
      1037*(core L I c).length*panel P Q I c (countAt L)+
      2426*panel P Q I c (over L (core L I c))+794*panel P Q I c (countAt L) := by
  have hj := core_sub L I c
  have he := core_nodup L hn c
  have b := panel_le P Q I c (fun _ hv => on_core h hn hv)
  rw [panel_mul,panel_plus,panel_plus,panel_mul,panel_mul,panel_mul] at b
  exact scale_panel hq b
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.2))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).1))
    (bias_total P Q hj he (fun _ hv _ hi eq => by simp [over,(on_clean h hv hi eq).1]))
end

/-! The light excess is paid by the distance budget. -/

section
variable {I : List (Fin d)}

theorem excess_cost (h : Double L) (a : Nat) (J : List (Fin d)) (v : Window d) :
    2*(2*a+1)*over L J v ≤ J.length*countAt L v+
      2*(profit a L J v*countAt L v) := by
  by_cases e : countAt L v=2
  · by_cases t : J.length≤useAt L J v
    · have b := pay_light h a J v
      simp only [spent,storm,e,show ¬4≤2 by decide,ite_false,Nat.mul_zero,Nat.add_zero] at b
      have g : (2*a+1)*over L J v+(2*a+1)*J.length=(2*a+1)*useAt L J v := by
        rw [←Nat.mul_add,over,ite_eq_left e,Nat.sub_add_cancel t]
      rw [e]
      grind
    have g : over L J v=0 := by rw [over,ite_eq_left e]; omega
    simp [g]
  simp [over,e]

theorem budget_excess (P Q : Nat) (h : Double L) {a : Nat} (ha : 1≤a)
    (hi : I.Nodup) (c : Window d) :
    2*(2*a+1)*panel P Q I c (over L (core L I c)) ≤
      (core L I c).length*panel P Q I c (countAt L)+
      3*scale a*panel P Q I c (countAt L) := by
  have he := panel_le P Q I c (fun w _ => excess_cost h a (core L I c) w)
  rw [panel_mul,panel_plus,panel_mul,panel_mul] at he
  have b := distance_budget P Q ha (all_pair L I c) (core_sub L I c) (core_nodup L hi c)
  omega

def alpha (a : Nat) := 2084*(2*a+1)
def beta (a : Nat) := 1037*(2*a+1)+1213
def gamma (a : Nat) := 794*(2*a+1)+3639*scale a

theorem blend_price {u s m x a : Nat}
    (hp : 2084*s≤1037*u*m+2426*x+794*m)
    (hb : 2*(2*a+1)*x≤u*m+3*scale a*m) :
    alpha a*s≤beta a*(u*m)+gamma a*m := by
  have e := Nat.mul_le_mul_left (2*a+1) hp
  unfold alpha beta gamma
  grind

theorem panel_price (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) {a : Nat}
    (ha : 1≤a) (hi : I.Nodup) (c : Window d) :
    alpha a*panel P Q I c (useAt L (core L I c)) ≤
      beta a*((core L I c).length*panel P Q I c (countAt L))+
      gamma a*panel P Q I c (countAt L) :=
  blend_price (panel_estimate P hq h hi c) (budget_excess P Q h ha hi c)
end

end Ternary.Hoatzin
