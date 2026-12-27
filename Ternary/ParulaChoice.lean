import Ternary.ParulaVertical

namespace Ternary.Parula
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I J : List (Fin d)}
open Plover Loon
open Zosterops (orderRate rankRate fixedRate tune)
variable {U Z : Weight d} {P Q A B F : Nat} {V : Register d}

/-! Price just the accepted panels, and use the request capacity. -/

section
theorem accepted (pr : PanelRate L A B F) (g : Pays L V U)
    (P : Nat) (hq : 0<Q) (hi : I.Nodup) (c : Window d) :
    A*panel P Q I c (accept U I (meter L I)) ≤
      B*panel P Q I c (Loon.price V I) + F*panel P Q I c (Loon.mass V) := by
  by_cases he : near U I c=0
  · have h0 (v : Window d) (hv : shares I c v) : U v = 0 := by
      apply Classical.byContradiction
      intro hn
      have := noticed hv (show 0<U v by omega)
      omega
    have hr := panel_le P Q I c (fun v hv => g.axis I v (h0 v hv))
    have hm := panel_le P Q I c (fun v hv => g.full v (h0 v hv))
    have hw := panel_le P Q I c (show ∀ v, shares I c v →
        accept U I (meter L I) v ≤ meter L I v from
      fun v _ => by unfold accept; split <;> omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hw)
      (Nat.le_trans (pr P hq hi c)
        (Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hm)))
  have hw := panel_le P Q I c (show ∀ v, shares I c v →
      accept U I (meter L I) v ≤ 0 * meter L I v from
    fun v hv => by simp [accept,←shared U hv,he])
  rw [panel_mul,Nat.zero_mul] at hw
  rw [Nat.eq_zero_of_le_zero hw,Nat.mul_zero]
  exact Nat.zero_le _

theorem clean_bill (pr : PanelRate L A B F) (g : Pays L V U)
    (P : Nat) (hq : 0<Q) (hi : I.Nodup) :
    A*census P Q (accept U I (meter L I)) ≤
      B*census P Q (Loon.price V I) + F*census P Q (Loon.mass V) := by
  have ht := census_mono 1 1 (accepted pr g P hq hi)
  simp only [census_mul,census_add,panels P Q hi] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^I.length from Nat.pow_pos (by decide))
  grind

theorem invoice_price (h : Double L) (pr : PanelRate L A B F)
    (g : Pays L V U) (s : Shadow U Z) (P : Nat) (hq : 0<Q) (hi : I.Nodup) :
    orderRate A Q * census P Q (orders L I) ≤
      rankRate B P * census P Q (Loon.price V I) +
        fixedRate F P * census P Q (Loon.mass V) +
        orderRate A Q * census P Q (losses L (posted V Z) I) := by
  have := Nat.mul_le_mul_left A (invoice h g s P Q I)
  have := Nat.mul_le_mul_left P (clean_bill pr g P hq hi)
  unfold orderRate rankRate fixedRate
  grind

theorem bound_fee (L : List (Box d)) (R : Weight d) (r t : Nat)
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    avg d r t (fun I => census P Q (losses L R I)) ≤
      r*(5*r+t)^d*census P Q R := by
  have hx (v : Window d) :
      (r+t)*draw r t (axes d) (fun I => losses L R I v) ≤
        r*draw r t (axes d) (fun I => near R I v) := by
    have hh := suppress r t (no_repeat d) (ask L v) (fun I => near R I v)
      (fun _ _ h => grow R v h)
    rw [sums] at hh
    apply Nat.le_trans hh
    have := Nat.mul_le_mul_left r (capacity L v)
    apply Nat.mul_le_mul_right
    omega
  have hv := census_mono P Q hx
  rw [census_mul,census_mul,←draw_census r t (axes d) P Q (losses L R),
    ←draw_census r t (axes d) P Q (near R)] at hv
  have hb := draw_le r t (no_repeat d) (fun I _ _ => near_bound R I hz hq hp)
  have he (I : List (Fin d)) : 5^I.length*census P Q R =
      census P Q R*5^I.length := Nat.mul_comm _ _
  simp only [he,draw_mul,draw_power,axes_size] at hb
  apply Nat.le_trans hv
  have := Nat.mul_le_mul_left r hb
  grind
end

end Ternary.Parula
