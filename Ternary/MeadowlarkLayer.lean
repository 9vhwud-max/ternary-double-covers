import Ternary.MeadowlarkTest

/-! The endpoint argument with zero price on all-letter windows. -/
namespace Ternary.Meadowlark
open Lower Chart
set_option maxHeartbeats 3590000
set_option maxRecDepth 4096

open Chart.Step
variable {d : Nat} {L : List (Box d)}
section
variable (F : Nat → Nat)

private def fee (L : List (Box d)) (i : Fin d) (c : Window d) :=
  F (stars c + 1) * Step.endpoint (units L c) i

private def demand (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => fee F L i (child c i v)) else 0

private theorem collect (f : F 0=0) (h : StarLit L) (c : Window d) :
    50400 * F (stars c) ≤ 25200 * F (stars c) * (units L c).length +
      sumI (fun i => demand F L i c) := by
  by_cases hs : stars c=0
  · rw [hs,f,Nat.mul_zero];exact Nat.zero_le _
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho⟩ := odd h c hs hz
    have ht : 50400 * F (stars c) ≤ demand F L i c := by
      simp only [demand, hi, ite_true, fee, stars_child c i hi, child_edges L c hz i hi,
        sum3, ← Nat.mul_add]
      rw [Nat.mul_comm 50400]
      apply Nat.mul_le_mul_left
      apply Step.odd_endpoint _ _ (edge_pair L c i) (degrees h c hz i hi) ho
      intro j hj
      refine ⟨axis c j, ?_⟩
      intro b hb
      have hp := of_decide_eq_true (List.mem_filter.mp hb).2
      exact edge_compatible i hi hp.1 hp.2 j hj
    exact Nat.le_trans (Nat.le_trans ht (sumI_ge (fun i => demand F L i c) i)) (Nat.le_add_left _ _)
  · have he := section_even h c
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

theorem layer (f : F 0=0) (h : StarLit L) :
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
  have hu := census_mono 1 1 (collect F f h)
  rw [census_add] at hu
  have htotal := Nat.le_trans hu (Nat.add_le_add_left hh _)
  rw [← census_add] at htotal
  rw [← layer_total, ← layer_units L (fun k t => 25200*F t + F (t+1)*score k)]
  exact Nat.le_trans htotal (census_mono 1 1 fun c => sum_fee F c L)

end

end Ternary.Meadowlark
