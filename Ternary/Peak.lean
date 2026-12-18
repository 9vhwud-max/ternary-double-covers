import Ternary.FlagCharge
import Ternary.Routing

/-! # Two envelopes for the refined moment
The price for a routed square now carries the *destination pair count*.
We pay for a blocked direction locally, using a second quadratic only
near the all-pair end of the distribution of box types. -/
namespace Ternary.Chart.Peak
open Lower

def cap (l k : Nat) := max ((96*l+192*k+118)^2) (94080*k^2)

private theorem twice (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind

theorem low_score (l k r q : Nat) (h1 : q ≤ r) (h2 : r ≤ k) :
    441*l*(100*r+156*q) + 68208*(q*(2*k+1)) + 4704*(19*(k*q)+15*q) ≤
      (96*l+192*k+118)^2 + 68208*(q*(3*r)) + 4704*(30*q^2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h1
  by_cases h : 75*l ≤ 348*q
  · have := Nat.mul_le_mul_right m h
    have := twice (96*l+192*k+118) (588*q)
    grind
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 348*q ≤ 75*l by omega)
    have he : 588*q + (192*m+1*w) ≤ 96*l+192*(q+m+n)+118 := by omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le he
    have hy := twice (192*m) (1*w)
    have hm := congrArg (· * m) hw
    have ha := congrArg (· * q) hz
    rw [hz]
    grind

theorem high_score (l k t : Nat) (ht : t ≤ k) :
    441*l*(167*k) + 94080*(k*t) ≤ cap l k + 73647*l*t := by
  have ha : 73647*l*k ≤ cap l k := by
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    have := twice (96*l) (192*k)
    grind
  have hb : 94080*k^2 ≤ cap l k := Nat.le_max_right _ _
  rcases Nat.le_total (94080*k) (73647*l) with h|h
  · have := Nat.mul_le_mul_right t h
    grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
    have := Nat.mul_le_mul_right m h
    grind

variable {d : Nat} {L : List (Box d)}

theorem ex_le (L : List (Box d)) (c : Window d) (b : Box d) :
    excluded L c b ≤ pairs b := by
  rw [← sumI_pairs]
  apply sumI_mono
  intro i
  unfold ex
  split
  · simp
  · split <;> simp

def price (L : List (Box d)) (c : Window d) (b : Box d) :=
  if (units L c).length = 2 then 100*prodN (units L c)+156*goodN L c else 167*pairs b

def momentA (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun b => 19*(pairs b*goodN L c)+15*goodN L c)

def momentB (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun _ => 30*(goodN L c)^2)

theorem local_peak (h : Double L) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    441*(d+1)*price L c b + 68208*(goodN L c*(2*pairs b+1)) +
      4704*(19*(pairs b*goodN L c)+15*goodN L c) + 94080*(pairs b*excluded L c b) ≤
    cap (d+1) (pairs b) + 68208*(goodN L c*(3*prodN (units L c))) +
      4704*(30*(goodN L c)^2) + 73647*(d+1)*excluded L c b := by
  have hg := good_le h c
  unfold price
  split
  · next he =>
    have hz : excluded L c b = 0 := by simp only [excluded,ex,he,ite_true,Nat.mul_zero,sumI_zero]
    have hi := low_score (d+1) _ _ _ hg (prod_le _ hb)
    have hu : (96*(d+1)+192*pairs b+118)^2 ≤ cap (d+1) (pairs b) := Nat.le_max_left _ _
    rw [hz,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
    omega
  · next hn =>
    have z (i : Fin d) : prodAt (units L c) i = 0 := by
      unfold prodAt
      split
      · next he => simp [he] at hn
      · rfl
    have he : prodN (units L c) = 0 := by
      unfold prodN
      rw [show prodAt (units L c) = (fun _ => 0) from funext z, sumI_zero]
    rw [show goodN L c = 0 by omega]
    simpa using high_score (d+1) (pairs b) _ (ex_le L c b)


theorem peak_unit (h : Double L) (c : Window d) :
    441*(d+1)*total (units L c) (price L c) +
    68208*(goodN L c * incident (units L c)) + 4704*momentA L c +
    94080*total (units L c) (fun b => pairs b*excluded L c b) ≤
    total (units L c) (fun b => cap (d+1) (pairs b)) +
    68208*(goodN L c * (3*(units L c).length * prodN (units L c))) + 4704*momentB L c +
    73647*(d+1)*total (units L c) (excluded L c) := by
  have hh := total_le _ _ _ (local_peak h c)
  rw [total_plus,total_plus,total_plus,total_scale,total_scale,total_scale,total_scale,total_scale] at hh
  conv at hh => rhs; rw [total_plus,total_plus,total_plus,total_const,total_scale,total_scale _ (excluded L c) (73647*(d+1))]
  rw [incident, show 68208*(goodN L c * (3*(units L c).length * prodN (units L c))) =
    68208*(goodN L c*(3*prodN (units L c)))*(units L c).length by ac_rfl]
  exact hh

variable (P Q : Nat)

def FlagEstimate (P Q : Nat) (L : List (Box d)) : Prop :=
  ∀ b ∈ L, walk P Q b (fun c => 30*(goodN L c)^2 + 5*goodN L c) ≤
    walk P Q b (fun c => 19*(pairs b*goodN L c)+20*Cube.allSquares b L c)

theorem tight_moments (flags : FlagEstimate P Q L)
    (hr : total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + pairs b*excluded L c b))) :
    census P Q (momentB L) ≤ census P Q (momentA L) +
      20*census P Q (fun c => total (units L c) (fun b => pairs b*excluded L c b)) := by
  have hs := total_le L _ _ (fun b hb => flags b hb)
  simp only [walk_add, walk_mul, total_plus, total_scale] at hs
  simp only [total_plus, census_add] at hr
  unfold momentA momentB
  simp only [total_plus, total_scale, census_add, census_mul]
  have ec := walk_total P Q L (fun b c => pairs b * goodN L c)
  simp only [walk_mul] at ec
  rw [walk_total P Q L (fun _ c => goodN L c ^ 2), ec, walk_total P Q L (fun _ c => goodN L c)] at hs
  grind

theorem peak_weights (h : Double L) (flags : FlagEstimate P Q L) :
    677376*(d+1)*Q*(P+3*Q)^d ≤
    total L (fun b => (338688*(d+1)*Q + P*cap (d+1) (pairs b)) *
      ((2*Q)^pairs b * (P+Q)^(d-pairs b))) := by
  have hu := census_mono P Q (peak_unit h)
  simp only [census_add,census_mul] at hu
  have hc := compare_all P Q h
  have hm := tight_moments P Q flags (route_tight P Q h)
  have ht : 441*(d+1)*census P Q (fun c => total (units L c) (price L c)) ≤
      census P Q (fun c => total (units L c) (fun b => cap (d+1) (pairs b))) +
      73647*(d+1)*census P Q (fun c => total (units L c) (excluded L c)) := by
    grind
  rw [← unit_cost P Q L (fun b => 338688*(d+1)*Q + P*cap (d+1) (pairs b))]
  simp only [total_plus, total_const, total_scale, census_add, census_mul]
  have he := Nat.mul_le_mul_left (441*(d+1)) (revised P Q h)
  have ha := Nat.mul_le_mul_left P ht
  unfold price at ha
  grind

end Ternary.Chart.Peak
