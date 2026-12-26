import Ternary.ZosteropsCovered

/-! The uniform local estimate and its lift to weighted panels. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


theorem local_bound (h : Double L) (hp : Common L J c) (hj : J.Nodup) :
    182*room J (useAt L J) c + 13290*room J (spent L J) c ≤
    (81*J.length+1092)*room J (countAt L) c + (58314*J.length)*room J (storm L) c := by
  by_cases hu : 7 ≤ J.length
  · have ha := covered h hp hj
    obtain ⟨he,hb⟩ := stable hu
    unfold Covered at ha
    rw [he,hb,extra_zero hu,Nat.zero_mul,Nat.add_zero] at ha
    grind
  have ha := Nat.le_trans (simple h J c)
    (Nat.mul_le_mul_right _ (show J.length≤6 by omega))
  have hb := spent_cap L J c
  grind

theorem scale_sparse {P Q n a b y f m t s l r u : Nat} (hq : 0<Q)
    (h : 182*y+13290*f ≤ a*m+b*t)
    (hy : Q^n*y = (P+3*Q)^n*s)
    (hf : Q^n*f = (P+3*Q)^n*l)
    (hm : Q^n*m = (P+3*Q)^n*r)
    (ht : Q^n*t = (P+3*Q)^n*u) :
    182*s+13290*l ≤ a*r+b*u := by
  have e := Nat.mul_le_mul_left (Q^n) h
  apply Nat.le_of_mul_le_mul_left _ (show 0<(P+3*Q)^n from Nat.pow_pos (by omega))
  rw [Nat.mul_add,Nat.mul_add _ (a*r),Nat.mul_left_comm _ 182,Nat.mul_left_comm _ 13290,
      Nat.mul_left_comm _ a,Nat.mul_left_comm _ b,←hy,←hf,←hm,←ht]
  grind

theorem panel_sparse (h : Double L) (P : Nat) {Q : Nat} (hq : 0<Q)
    (hn : I.Nodup) (c : Window d) :
    182*panel P Q I c (useAt L (core L I c)) + 13290*panel P Q I c (spent L (core L I c)) ≤
      (81*(core L I c).length+1092)*panel P Q I c (countAt L) +
      (58314*(core L I c).length)*panel P Q I c (storm L) := by
  have hj := core_sub L I c
  have he := core_nodup L hn c
  have ht := panel_le P Q I c
    (fun v hv => local_bound h (from_panel (all_pair L I c) hj hv) he)
  rw [panel_plus,panel_mul,panel_mul,panel_plus,panel_mul,panel_mul] at ht
  exact scale_sparse hq ht
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.2))
    (bias_total P Q hj he (fun _ hv _ hi eq => by simp [spent,(on_clean h hv hi eq).2.1]))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).1))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.1))

end Ternary.Zosterops
