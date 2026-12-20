import Ternary.ActiveFiveReduction
import Ternary.StepTriangle

/-! Nonlinear layer prices for the modular reduction. We use only nonnegative
coefficients of point coverage: modular covers can have surplus volume. -/

namespace Ternary.Active.Modular
open Lower Chart Chart.Step

variable {d : Nat} {L : List (Box d)}

section
variable (F : Nat → Nat)

private def fee (L : List (Box d)) (i : Fin d) (c : Window d) :=
  F (stars c + 1) * Step.endpoint (units L c) i

private def demand (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => fee F L i (child c i v)) else 0

private theorem collect (h : Modular L) (c : Window d) :
    50400 * F (stars c) ≤ 25200 * F (stars c) * (units L c).length +
      sumI (fun i => demand F L i c) := by
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho⟩ := odd_dir h c hz
    have ht : 50400 * F (stars c) ≤ demand F L i c := by
      simp only [demand, hi, ite_true, fee, stars_child c i hi, child_edges L c hz i hi,
        sum3, ← Nat.mul_add]
      rw [Nat.mul_comm 50400]
      apply Nat.mul_le_mul_left
      apply Step.odd_endpoint _ _ (edge_pair L c i) (even_degrees h c hz i hi) ho
      intro j hj
      refine ⟨axis c j, ?_⟩
      intro b hb
      have hp := of_decide_eq_true (List.mem_filter.mp hb).2
      exact edge_compatible i hi hp.1 hp.2 j hj
    exact Nat.le_trans (Nat.le_trans ht (sumI_ge (fun i => demand F L i c) i)) (Nat.le_add_left _ _)
  · have he := even_units h c
    have := List.length_pos_iff.mpr hz
    have hm := Nat.mul_le_mul_left (25200 * F (stars c)) (show 2 ≤ (units L c).length by omega)
    omega

private theorem sum_fee (c : Window d) (L : List (Box d)) :
    25200*F (stars c)*(units L c).length + sumI (fun i => fee F L i c) ≤
    total (units L c) (fun b => 25200*F (stars c) + F (stars c+1)*score (pairs b)) := by
  unfold fee Step.endpoint
  rw [sumI_mul, sumI_swap, total_plus, total_const, total_scale]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply total_le
  intro b _
  by_cases h : (units L c).length = 2
  · simp only [h, ite_true, sumI_mul]
    exact Nat.div_mul_le_self _ _
  · simp only [h, ite_false, sumI_mul, sumI_pairs]
    exact floor _

theorem layer (h : Modular L) :
    allWeight d (fun t => 50400*F t) 0 ≤
      total L (fun b => 2^pairs b * costWeight (d-pairs b)
        (fun t => 25200*F t + F (t+1)*score (pairs b)) 0) := by
  have hj (i : Fin d) : census 1 1 (demand F L i) ≤ census 1 1 (fee F L i) := by
    have ht := transport 1 1 i (fee F L i)
    simp only [Nat.one_mul] at ht
    unfold demand
    rw [ht]
    apply census_mono
    intro c
    split <;> omega
  have hh := sumI_mono hj
  rw [← census_sumI, ← census_sumI] at hh
  have hu := census_mono 1 1 (collect F h)
  rw [census_add] at hu
  have htotal := Nat.le_trans hu (Nat.add_le_add_left hh _)
  rw [← census_add] at htotal
  rw [← layer_total, ← layer_units L (fun k t => 25200*F t + F (t+1)*score k)]
  exact Nat.le_trans htotal (census_mono 1 1 fun c => sum_fee F c L)

end

theorem restrict {L : List (Box (d+1))} (h : Modular L) (i : Fin (d+1)) (v : Fin 3) :
    Modular (restrictList L i v) := by
  intro c
  rw [restrict_total]
  have ht := h (extendAt c i (some v))
  have he : vol (extendAt c i (some v)) =
      (fun b => (axis b i).hit v * vol c (shrink b i)) := by
    funext b; exact oddSlice_vol b c i (some v)
  rw [he] at ht
  exact ht

private theorem sumI_constant (n a : Nat) : sumI (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Nat.succ_mul, Nat.add_comm]

theorem slice_price {b : Nat} (prev : ∀ A : List (Box d), Modular A → b ≤ A.length)
    {L : List (Box (d+1))} (h : Modular L) :
    3*(d+1)*b ≤ total L (fun x => d+1+pairs x) := by
  have bound (i : Fin (d+1)) : 3*b ≤ total L (fun x => 1 + isPair (axis x i)) := by
    have hs (v : Fin 3) : b ≤ total (restrictList L i v) (fun _ => 1) := by
      rw [total_const,Nat.one_mul]; exact prev _ (restrict h i v)
    have ht := Nat.add_le_add (Nat.add_le_add (hs 0) (hs 1)) (hs 2)
    simp only [restrict_total,Nat.mul_one,← total_plus,side_mass] at ht
    exact Nat.le_trans (by omega) ht
  have he := sumI_mono bound
  rw [sumI_constant,sumI_swap] at he
  simp only [sumI_add,sumI_constant,Nat.mul_one,sumI_pairs] at he
  rwa [show 3*(d+1)*b = (d+1)*(3*b) by ac_rfl]

def budget (d : Nat) (F : Nat → Nat) (k : Nat) :=
  2^k * costWeight (d-k) (fun t => 25200*F t + F (t+1)*Step.score k) 0

theorem step_bound {d b target : Nat}
    (prev : ∀ L : List (Box d), Modular L → b ≤ L.length)
    (f : List Nat) (c cap : Nat)
    (hcost : ∀ k : Fin (d+2),
      budget (d+1) (coeff f) k.val + c*(d+1+k.val) ≤ cap)
    (hstrict : (target-1)*cap <
      allWeight (d+1) (fun t => 50400*coeff f t) 0 + c*(3*(d+1)*b))
    {L : List (Box (d+1))} (h : Modular L) : target ≤ L.length := by
  have hs := slice_price prev h
  have hc := total_le L
      (fun x => budget (d+1) (coeff f) (pairs x) + c*(d+1+pairs x))
      (fun _ => cap) (fun x _ => hcost ⟨pairs x, Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_scale,total_const] at hc
  have hb := Nat.lt_of_lt_of_le hstrict
    (Nat.le_trans (Nat.add_le_add (layer (coeff f) h) (Nat.mul_le_mul_left c hs)) hc)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt hb
  rw [Nat.mul_comm cap]
  exact Nat.mul_le_mul_right _ (by omega)

theorem four {L : List (Box 4)} (h : Modular L) : 21 ≤ L.length :=
  step_bound (b := 11) (fun _ => sound cert3)
    [3,0,4,2,3] 0 1209600 (by decide +kernel) (by decide +kernel) h

theorem five {L : List (Box 5)} (h : Modular L) : 39 ≤ L.length :=
  step_bound (b := 21) (fun _ => four)
    [0,0,1,2,5,3] 403200 4032000 (by decide +kernel) (by decide +kernel) h

theorem six {L : List (Box 6)} (h : Modular L) : 72 ≤ L.length :=
  step_bound (b := 39) (fun _ => five)
    [0,0,40,72,176,355] 38707200 464486400 (by decide +kernel) (by decide +kernel) h

theorem seven {L : List (Box 7)} (h : Modular L) : 133 ≤ L.length :=
  step_bound (b := 72) (fun _ => six)
    [0,0,126,243,432,1110,1591] 290304000 4064256000
    (by decide +kernel) (by decide +kernel) h

theorem eight {L : List (Box 8)} (h : Modular L) : 247 ≤ L.length :=
  step_bound (b := 133) (fun _ => seven)
    [0,0,900,1770,3265,4975,16275,10178] 4838400000 77414400000
    (by decide +kernel) (by decide +kernel) h

end Ternary.Active.Modular
