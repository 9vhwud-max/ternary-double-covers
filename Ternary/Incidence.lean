import Ternary.Charging
import Ternary.Envelope

/-! Combine the two weighted double counts. All divisions of the paper
    have been cleared; the proof needs no limits or real arithmetic. -/
namespace Ternary
namespace Chart
open Lower

private theorem square (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

/-- Integer form of the low-degree quadratic estimate. -/
theorem quadratic (d k r q : Nat) (hq : q ≤ r) (hr : r ≤ k) :
    4*(d+1)*(r+2*q) + 12*q*(2*k+1) ≤
      (d+2+2*k)^2 + 12*q*(3*r) := by
  by_cases h : d+1 ≤ 9*q
  · have hn := Nat.mul_le_mul_right r h
    have ht : (d+1)*r + 9*q*q ≤ 9*q*r + (d+1)*q := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hq
      have := Nat.mul_le_mul_right s h
      rw [hs]; grind
    have := square (d+2+2*k) (6*q)
    grind
  · have he : 4*(d+1)*r + 36*q*k ≤ 4*(d+1)*k + 36*q*r := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
      have := Nat.mul_le_mul_right s (show 9*q ≤ d+1 by omega)
      rw [hs]; grind
    have hu := Nat.mul_le_mul_left (d+1) (show 9*q ≤ d+1 by omega)
    by_cases hk : k = 0
    · have : q = 0 := by omega
      have : r = 0 := by omega
      grind
    have hw := Nat.mul_le_mul_left q (show 1 ≤ k by omega)
    grind

theorem high_quadratic (d k : Nat) :
    4*(d+1)*(2*k) ≤ (d+2+2*k)^2 := by
  have := square (d+1) (2*k)
  grind

variable {d : Nat} {L : List (Box d)}

def g9 (U : List (Box d)) (q : Nat) (b : Box d) :=
  if U.length = 2 then prodN U + 2*q else 2*pairs b

theorem bill_eq (L : List (Box d)) (c : Window d) :
    bill L c = total (units L c) (g9 (units L c) (goodN L c)) := by
  unfold bill transfer pay g9 goodN prodN
  by_cases he : (units L c).length = 2
  · simp only [he, ite_true, sumI_mul, sumI_add, total_const, Nat.mul_comm _ 2]
  · simp only [he, ite_false, sumI_mul, sumI_swap, sumI_pairs, total_scale]

theorem individual (h : Double L) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    4*(d+1)*g9 (units L c) (goodN L c) b + 12*goodN L c*(2*pairs b+1) ≤
      (d+2+2*pairs b)^2 + 12*goodN L c*(3*prodN (units L c)) := by
  have hg := good_le h c
  unfold g9
  split
  · exact quadratic _ _ _ _ hg (prod_le _ hb)
  · next hn =>
    have he : prodN (units L c) = 0 := by
      have z (i : Fin d) : prodAt (units L c) i = 0 := by
        unfold prodAt
        split
        · next he => simp [he] at hn
        · rfl
      unfold prodN
      rw [show prodAt (units L c) = (fun _ => 0) from funext z, sumI_zero]
    rw [show goodN L c = 0 by omega]
    simpa using high_quadratic d (pairs b)

theorem local_budget (h : Double L) (c : Window d) :
    4*(d+1)*bill L c + 12*(goodN L c * incident (units L c)) ≤
    total (units L c) (fun b => (d+2+2*pairs b)^2) +
      12*(goodN L c * (3*(units L c).length * prodN (units L c))) := by
  have he := total_le _ _ _ (individual h c)
  rw [total_plus, total_scale, total_scale] at he
  conv at he => rhs; rw [total_plus, total_const]
  rw [bill_eq, incident]
  rw [← Nat.mul_assoc 12 _ (total _ _), show
      12*(goodN L c * (3*(units L c).length * prodN (units L c))) =
        12*goodN L c*(3*prodN (units L c))*(units L c).length by ac_rfl]
  exact he

variable (P Q : Nat)

theorem budget (h : Double L) :
    4*(d+1)*census P Q (bill L) ≤
      census P Q (fun c => total (units L c) (fun b => (d+2+2*pairs b)^2)) := by
  have hh := census_mono P Q (local_budget h)
  rw [census_add, census_mul, census_mul, census_add, census_mul] at hh
  have ht := compare_all P Q h
  omega

/-- Universal bound before optimizing the star and singleton weights. -/
theorem triangle_weighted (h : Double L) :
    72*(d+1)*Q*(P+3*Q)^d ≤
    total L (fun b => (36*(d+1)*Q + P*(d+2+2*pairs b)^2) *
      ((2*Q)^pairs b * (P+Q)^(d-pairs b))) := by
  rw [← unit_cost P Q L (fun b => 36*(d+1)*Q + P*(d+2+2*pairs b)^2)]
  simp only [total_plus, total_const, total_scale, census_add, census_mul]
  have he := Nat.mul_le_mul_left (4*(d+1)) (endpoint_mass P Q h)
  have hh := Nat.mul_le_mul_left P (budget P Q h)
  grind

end Chart

open Lower

/-- A slightly sharper bound than the manuscript's original Appendix A. -/
theorem triangle_sharp {d : Nat} {L : List (Box d)} (h : Double L) :
    36 * 2^d ≤ (2*d+27)*L.length := by
  let P := d+12
  let Q := d+8
  let C := 2*(d+1)*Q*(P+3*Q)^d
  have hpos : 0 < C := Nat.mul_pos (Nat.mul_pos (by omega) (by unfold Q; omega))
    (Nat.pow_pos (by unfold P Q; omega))
  have h₁ := Nat.mul_le_mul_left (2^d) (Chart.triangle_weighted P Q h)
  rw [← Chart.total_scale] at h₁
  have h₂ := Chart.total_le L _ (fun _ => 2*(d+1)*Q*(2*d+27)*(P+3*Q)^d)
    (fun b _ => Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)
      (Envelope.weight_bound (pairs_le b)))
  rw [Chart.total_const] at h₂
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = 2^d*(72*(d+1)*Q*(P+3*Q)^d) := by unfold C; grind
    _ ≤ _ := Nat.le_trans h₁ h₂
    _ = _ := by unfold C; ac_rfl

/-- The exact claim of Appendix A, deduced without hypotheses on d. -/
theorem appendix_bound {d : Nat} {L : List (Box d)} (h : Double L) :
    18 * 2^d ≤ (d+14)*L.length := by
  have ha := triangle_sharp h
  rw [Nat.add_mul, Nat.mul_assoc] at ha
  rw [Nat.add_mul]
  omega

end Ternary
