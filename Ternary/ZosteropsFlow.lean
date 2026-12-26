import Ternary.ZosteropsRate

/-! Sample axes for an arbitrary certified price. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

variable {A B F : Nat}



variable (r : Nat) {P Q : Nat}
theorem collective (h : Double L) (pr : Rate L A B F)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    orderRate A Q * (coin r d d * census P Q (fun v => sumI (ask L v))) ≤
      rankRate B P * (coin r d d * census P Q (fun v => total (units L v) pairs)) +
        fixedRate F P * ((r+d) * (urn r d d * census P Q (countAt L))) +
        orderRate A Q * (r*(5*r+d)^d*census P Q (countAt L)) := by
  have hb := draw_le r d (no_repeat d) (fun I _ hn => joint_block h P hz pr hn)
  rw [draw_plus,draw_plus,draw_mul,draw_mul,
    draw_const,draw_mul] at hb
  rw [←average_orders r d L,←average_rank r d L]
  have hf := Nat.mul_le_mul_left (orderRate A Q) (average_failures r d L hz hq hp)
  have ht := Nat.mul_le_mul_left (r+d) hb
  rw [axes_size] at ht
  unfold avg at *
  unfold urn
  grind

theorem pool_joint (h : Double L) (pr : Rate L A B F)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) (hd : 0<d) :
    2*orderRate A Q*r*(P+3*Q)^d ≤
      2*rankRate B P*r*census P Q (fun v => total (units L v) pairs) +
      (2*fixedRate F P*(r+d) + orderRate A Q*r*(2*bulk r+1))*census P Q (countAt L) := by
  have h1 := Nat.mul_le_mul_left 2 (collective r h pr hz hq hp)
  have h2 := Nat.mul_le_mul_left (orderRate A Q * coin r d d) (base_price h P Q)
  have hi : (5*r+d)^d ≤ bulk r * urn r d d := by
    unfold bulk urn
    rw [show 5*r+d=r+d+2*(2*r) by omega]
    exact inflate_steps _ _ _ (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left (2*orderRate A Q*r*census P Q (countAt L)) hi
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < urn r d d from Nat.pow_pos (show 0 < r+d by omega))
  unfold coin at h1 h2
  grind

end Ternary.Zosterops
