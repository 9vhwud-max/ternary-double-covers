import Ternary.PloverMean

/-! Combine the block inequalities without assuming any independence of the boxes. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

variable (r : Nat) {P Q : Nat}
theorem all_blocks (h : Double L) {a : Nat} (ha : 1 ≤ a)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    requestPrice a Q * (coin r d d * census P Q (fun v => sumI (ask L v))) ≤
      rankPrice a P * (coin r d d * census P Q (fun v => total (units L v) pairs)) +
        fixedPrice a P * ((r+d) * (urn r d d * census P Q (countAt L))) +
        requestPrice a Q * (r*(5*r+d)^d*census P Q (countAt L)) := by
  have hb := draw_le r d (no_repeat d) (fun I _ hn => block h P Q ha hn)
  rw [draw_plus,draw_plus,draw_mul,draw_mul,
    draw_const,draw_mul] at hb
  rw [←average_orders r d L,←average_rank r d L]
  have hf := Nat.mul_le_mul_left (requestPrice a Q) (average_failures r d L hz hq hp)
  have ht := Nat.mul_le_mul_left (r+d) hb
  rw [axes_size] at ht
  unfold avg at *
  unfold urn
  grind

theorem base_price (h : Double L) (P Q : Nat) :
    2*(P+3*Q)^d ≤ census P Q (countAt L) + 2*census P Q (fun v => sumI (ask L v)) := by
  have hu := census_mono P Q (assigned h)
  rwa [census_const,census_add,census_mul] at hu

theorem inflate_steps (n t j : Nat) (hn : 0<n) (hj : j≤n) :
    (n+2*t)^j ≤ 9^t*n^j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp := Drake.nine_times (n+2*t) j (by omega) (by omega)
    have := Nat.mul_le_mul_left 9 ih
    rw [Nat.pow_succ 9,show n+2*(t+1)=n+2*t+2 by omega]
    grind

def bulk (r : Nat) := 9^(2*r)

theorem pooled (h : Double L) {a : Nat} (ha : 1 ≤ a)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) (hd : 0<d) :
    2*requestPrice a Q*r*(P+3*Q)^d ≤
      2*rankPrice a P*r*census P Q (fun v => total (units L v) pairs) +
      (2*fixedPrice a P*(r+d) + requestPrice a Q*r*(2*bulk r+1))*census P Q (countAt L) := by
  have h1 := Nat.mul_le_mul_left 2 (all_blocks r h ha hz hq hp)
  have h2 := Nat.mul_le_mul_left (requestPrice a Q * coin r d d) (base_price h P Q)
  have hi : (5*r+d)^d ≤ bulk r * urn r d d := by
    unfold bulk urn
    rw [show 5*r+d=r+d+2*(2*r) by omega]
    exact inflate_steps _ _ _ (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left (2*requestPrice a Q*r*census P Q (countAt L)) hi
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < urn r d d from Nat.pow_pos (show 0 < r+d by omega))
  unfold coin at h1 h2
  grind

end Ternary.Plover
