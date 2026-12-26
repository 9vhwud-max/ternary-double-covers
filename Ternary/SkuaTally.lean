import Ternary.SkuaBias

/-! The sparse price on a panel, with a constant cost per heavy point per clean axis. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem balance_sparse {P Q n a b y m t s r u : Nat} (hq : 0<Q)
    (h : 182*y ≤ a*m+b*t)
    (hy : Q^n*y = (P+3*Q)^n*s)
    (hm : Q^n*m = (P+3*Q)^n*r)
    (ht : Q^n*t = (P+3*Q)^n*u) :
    182*s ≤ a*r+b*u := by
  have e := Nat.mul_le_mul_left (Q^n) h
  apply Nat.le_of_mul_le_mul_left _ (show 0<(P+3*Q)^n from Nat.pow_pos (by omega))
  rw [Nat.mul_add,Nat.mul_left_comm _ 182,Nat.mul_left_comm _ a,Nat.mul_left_comm _ b,
    ←hy,←hm,←ht,Nat.mul_left_comm 182,Nat.mul_left_comm a,Nat.mul_left_comm b,←Nat.mul_add]
  exact e

theorem sparse (h : Double L) (P : Nat) {Q : Nat} (hq : 0<Q)
    (hn : I.Nodup) (c : Window d) :
    182*panel P Q I c (useAt L (core L I c)) ≤
      (81*(core L I c).length+1092)*panel P Q I c (countAt L) +
      (58400*(core L I c).length)*panel P Q I c (storm L) := by
  have hj := core_sub L I c
  have he := core_nodup L hn c
  have ht := panel_le P Q I c
    (fun v hv => local_cost h (from_panel (all_pair L I c) hj hv) he)
  rw [panel_mul,panel_plus,panel_mul,panel_mul] at ht
  exact balance_sparse hq ht
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.2))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).1))
    (bias_total P Q hj he (fun _ hv _ hi eq => (on_clean h hv hi eq).2.1))

end Ternary.Skua
