import Ternary.AnhingaPrice

namespace Ternary.Anhinga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}

/-! Pass the maximum-distance error to weighted panels. -/

section
theorem vanish (he : countAt L v=0) (J : List (Fin d)) : Xantus.drift L J v=0 := by
  have hz : units L v=[] := List.length_eq_zero_iff.mp he
  simp [Xantus.drift,Vireo.diameter,hz,Vireo.peak]

theorem point (h : Double L) (a : Nat) (J : List (Fin d)) (v : Window d) :
    2*(2*a+1)*Xantus.drift L J v ≤ J.length*countAt L v+4*Vireo.premium a L J v := by
  by_cases he : countAt L v=0
  · simp [vanish he]
  have ht := Nat.mul_le_mul_left J.length
    (show 2≤countAt L v by rw [twice h] at he ⊢; omega)
  let t := Vireo.diameter L J v
  let u := J.length
  change 2*(2*a+1)*(2*t-u) ≤ u*countAt L v+4*((2*a+1)*t-(a+1)*u)
  by_cases hc : u≤2*t
  · have hh := congrArg (fun n => (2*a+1)*n) (Nat.sub_add_cancel hc)
    have hz : (2*a+1)*t ≤ (2*a+1)*t-(a+1)*u+(a+1)*u := by omega
    change u*2≤u*countAt L v at ht
    grind
  simp [show 2*t-u=0 by omega]

theorem pay (P Q : Nat) (h : Double L) {a : Nat} (ha : 1≤a)
    {I : List (Fin d)} (hi : I.Nodup) (c : Window d) :
    2*(2*a+1)*panel P Q I c (Xantus.drift L (core L I c)) ≤
      (core L I c).length*panel P Q I c (countAt L)+
      4*scale a*panel P Q I c (countAt L) := by
  have he := panel_le P Q I c (fun w _ => point h a (core L I c) w)
  rw [panel_mul,panel_plus,panel_mul,panel_mul] at he
  have b := Vireo.diameter_bill P Q ha (all_pair L I c) (core_sub L I c) (core_nodup L hi c)
  grind
end

/-! From an invariant field to one panel. -/

section
def Local (A B C E : Nat) : Prop :=
  ∀ {n : Nat} {W : List (Box n)} {I : List (Fin n)} (P : Field W I),
    A*P.sum (useAt W I) ≤ B*I.length*P.sum (countAt W)+
      (2*C)*P.sum (Xantus.drift W I)+E*P.sum (countAt W)

variable {A B C E : Nat}
variable {c : Window d} {I : List (Fin d)}

variable (pr : Local A B C E)
include pr

theorem stamped (h : Double L) (hn : J.Nodup)
    (hc : ∀ i∈J, Clean L J v i) :
    A*room J (useAt L J) v ≤ B*J.length*room J (countAt L) v+
      (2*C)*room J (Xantus.drift L J) v+E*room J (countAt L) v :=
  pr (grid h hn v hc)

theorem on_core (h : Double L) (hn : I.Nodup) (hv : shares I c v) :
    A*room (core L I c) (useAt L (core L I c)) v ≤
      B*(core L I c).length*room (core L I c) (countAt L) v+
      (2*C)*room (core L I c) (Xantus.drift L (core L I c)) v+
      E*room (core L I c) (countAt L) v := by
  apply stamped pr h (core_nodup L hn c)
  intro i hi w hw
  exact ((core_iff L I c i).mp hi).2 _ (hv.trans (hw.restrict (core_sub L I c)))

theorem panel_estimate (P : Nat) {Q : Nat} (hq : 0<Q) (h : Double L) (hn : I.Nodup)
    (c : Window d) :
    A*panel P Q I c (useAt L (core L I c)) ≤
      B*(core L I c).length*panel P Q I c (countAt L)+
      (2*C)*panel P Q I c (Xantus.drift L (core L I c))+E*panel P Q I c (countAt L) := by
  have hj := core_sub L I c
  have he := core_nodup L hn c
  have b := panel_le P Q I c (fun _ hv => on_core pr h hn hv)
  rw [panel_mul,panel_plus,panel_plus,panel_mul,panel_mul,panel_mul] at b
  exact Kiskadee.scale_panel hq b
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.2))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).1))
    (bias_total P Q hj he (fun _ hv _ hi eq => vanish (on_clean h hv hi eq).1 _))
end

end Ternary.Anhinga
