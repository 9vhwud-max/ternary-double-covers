import Ternary.PloverSample

/-! Compute both sampling means and the total price of failed unanimity. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def urn (r t d : Nat) := (r+t)^d
def coin (r t d : Nat) := r*urn r t d

variable (r t : Nat) (L : List (Box d))
noncomputable def avg (d r t : Nat) (f : List (Fin d) → Nat) :=
    (r+t)*draw r t (axes d) f

theorem average_orders (P Q : Nat) :
    avg d r t (fun I => census P Q (orders L I)) =
      coin r t d*census P Q (fun v => sumI (ask L v)) := by
  unfold avg coin urn
  rw [draw_census r t _ P Q (orders L),←census_mul,←census_mul]
  apply congrArg; funext v
  unfold orders
  rw [draw_linear,axes_size,sums]

theorem average_rank (P Q : Nat) :
    avg d r t (fun I => census P Q (priceAt L I)) =
      coin r t d*census P Q (fun v => total (units L v) pairs) := by
  unfold avg coin urn
  rw [draw_census r t _ P Q (priceAt L),←census_mul,←census_mul]
  apply congrArg; funext v
  unfold priceAt
  rw [draw_total r t _ _ (fun I b => panelRank I b),←total_scale,←total_scale]
  apply congrArg (total (units L v))
  funext b
  unfold panelRank
  rw [draw_linear,axes_size,sums,sumI_pairs]

theorem average_failures {P Q : Nat} (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    avg d r t (fun I => census P Q (fails L I)) ≤
      r*(5*r+t)^d*census P Q (countAt L) := by
  have hx (v : Window d) :
      (r+t)*draw r t (axes d) (fun I => fails L I v) ≤
        r*draw r t (axes d) (fun I => busy L I v) := by
    have hh := suppress r t (no_repeat d) (ask L v) (fun I => busy L I v)
      (fun _ _ h => busy_le L v h)
    rw [sums] at hh
    apply Nat.le_trans hh
    have := Nat.mul_le_mul_left r (capacity L v)
    apply Nat.mul_le_mul_right
    omega
  have hv := census_mono P Q hx
  rw [census_mul,census_mul,←draw_census r t (axes d) P Q (fails L),
    ←draw_census r t (axes d) P Q (busy L)] at hv
  have hb := draw_le r t (no_repeat d) (fun I _ _ => busy_bound L I hz hq hp)
  have he (I : List (Fin d)) :
      5^I.length*census P Q (countAt L) = census P Q (countAt L)*5^I.length := Nat.mul_comm _ _
  simp only [he,draw_mul,draw_power,axes_size] at hb
  apply Nat.le_trans hv
  have := Nat.mul_le_mul_left r hb
  grind

end Ternary.Plover
