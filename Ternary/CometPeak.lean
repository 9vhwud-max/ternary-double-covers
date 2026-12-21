import Ternary.Peak
import Ternary.Routing

/-! The Gram estimate gives a different quadratic. Use eight times the
unscaled cap so that the new price and both multipliers are integral. -/
namespace Ternary.Chart.CometPeak
open Lower

def cap (l k : Nat) := 8 * max ((93*l+186*k+131)^2) (87552*k^2)

private theorem twice (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind

theorem low_score (l k r q : Nat) (h1 : q ≤ r) (h2 : r ≤ k) :
    3348*l*(108*r+148*q) + 506880*(q*(2*k+1)) + 9216*(76*(k*q)+76*q) ≤
      8*(93*l+186*k+131)^2 + 506880*(q*(3*r)) + 9216*(123*q^2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h1
  by_cases h : 837*l ≤ 3520*q
  · have := Nat.mul_le_mul_right m h
    have := twice (93*l+186*k+131) (576*q)
    grind
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 3520*q ≤ 837*l by omega)
    have he : 18432*q + (5952*m+3*w) ≤ 32*(93*l+186*(q+m+n)+131) := by omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le he
    have hy := twice (5952*m) (3*w)
    have hm := congrArg (· * m) hw
    have ha := congrArg (· * q) hz
    have hs := congrArg (· ^ 2) hz
    grind

theorem high_score (l k t : Nat) (ht : t ≤ k) :
    3348*l*(165*k) + 700416*(k*t) ≤ cap l k + 552420*l*t := by
  have ha : 552420*l*k ≤ cap l k := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left 8 (Nat.le_max_left _ _))
    have := twice (93*l) (186*k)
    grind
  have hb : 700416*k^2 ≤ cap l k := by
    rw [show 700416*k^2=8*(87552*k^2) by grind]
    exact Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  rcases Nat.le_total (700416*k) (552420*l) with h|h
  · have := Nat.mul_le_mul_right t h
    grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
    have := Nat.mul_le_mul_right m h
    grind

variable {d : Nat} {L : List (Box d)}

def price (L : List (Box d)) (c : Window d) (b : Box d) :=
  if (units L c).length = 2 then 108*prodN (units L c)+148*goodN L c else 165*pairs b

def momentA (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun b => 76*(pairs b*goodN L c)+76*goodN L c)

def momentB (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun _ => 123*(goodN L c)^2)

theorem local_peak (h : Double L) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    3348*(d+1)*price L c b + 506880*(goodN L c*(2*pairs b+1)) +
      9216*(76*(pairs b*goodN L c)+76*goodN L c) + 700416*(pairs b*excluded L c b) ≤
    cap (d+1) (pairs b) + 506880*(goodN L c*(3*prodN (units L c))) +
      9216*(123*(goodN L c)^2) + 552420*(d+1)*excluded L c b := by
  have hg := good_le h c
  unfold price
  split
  · next he =>
    have hz : excluded L c b = 0 := by simp only [excluded,ex,he,ite_true,Nat.mul_zero,sumI_zero]
    have hi := low_score (d+1) _ _ _ hg (prod_le _ hb)
    have hu : 8*(93*(d+1)+186*pairs b+131)^2 ≤ cap (d+1) (pairs b) :=
      Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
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
    simpa using high_score (d+1) (pairs b) _ (Peak.ex_le L c b)


theorem peak_unit (h : Double L) (c : Window d) :
    3348*(d+1)*total (units L c) (price L c) +
    506880*(goodN L c * incident (units L c)) + 9216*momentA L c +
    700416*total (units L c) (fun b => pairs b*excluded L c b) ≤
    total (units L c) (fun b => cap (d+1) (pairs b)) +
    506880*(goodN L c * (3*(units L c).length * prodN (units L c))) + 9216*momentB L c +
    552420*(d+1)*total (units L c) (excluded L c) := by
  have hh := total_le _ _ _ (local_peak h c)
  rw [total_plus,total_plus,total_plus,total_scale,total_scale,total_scale,total_scale,total_scale] at hh
  conv at hh => rhs; rw [total_plus,total_plus,total_plus,total_const,total_scale,total_scale _ (excluded L c) (552420*(d+1))]
  rw [incident, show 506880*(goodN L c * (3*(units L c).length * prodN (units L c))) =
    506880*(goodN L c*(3*prodN (units L c)))*(units L c).length by ac_rfl]
  exact hh

variable (P Q : Nat)

def GramEstimate (P Q : Nat) (L : List (Box d)) : Prop :=
  ∀ b ∈ L, walk P Q b (fun c => 123*(goodN L c)^2) ≤
    walk P Q b (fun c => 76*(pairs b*goodN L c)+76*Cube.allSquares b L c)

theorem tight_moments (flags : GramEstimate P Q L)
    (hr : total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + pairs b*excluded L c b))) :
    census P Q (momentB L) ≤ census P Q (momentA L) +
      76*census P Q (fun c => total (units L c) (fun b => pairs b*excluded L c b)) := by
  have hs := total_le L _ _ (fun b hb => flags b hb)
  simp only [walk_add, walk_mul, total_plus, total_scale] at hs
  simp only [total_plus, census_add] at hr
  unfold momentA momentB
  simp only [total_plus, total_scale, census_add, census_mul]
  have ec := walk_total P Q L (fun b c => pairs b * goodN L c)
  simp only [walk_mul] at ec
  rw [walk_total P Q L (fun _ c => goodN L c ^ 2), ec] at hs
  grind

theorem peak_weights (h : Double L) (flags : GramEstimate P Q L) :
    5142528*(d+1)*Q*(P+3*Q)^d ≤
    total L (fun b => (2571264*(d+1)*Q + P*cap (d+1) (pairs b)) *
      ((2*Q)^pairs b * (P+Q)^(d-pairs b))) := by
  have hu := census_mono P Q (peak_unit h)
  simp only [census_add,census_mul] at hu
  have hc := compare_all P Q h
  have hm := tight_moments P Q flags (route_tight P Q h)
  have ht : 3348*(d+1)*census P Q (fun c => total (units L c) (price L c)) ≤
      census P Q (fun c => total (units L c) (fun b => cap (d+1) (pairs b))) +
      552420*(d+1)*census P Q (fun c => total (units L c) (excluded L c)) := by
    grind
  rw [← unit_cost P Q L (fun b => 2571264*(d+1)*Q + P*cap (d+1) (pairs b))]
  simp only [total_plus, total_const, total_scale, census_add, census_mul]
  have he := Nat.mul_le_mul_left (3348*(d+1)) (Peak.gram_charge P Q h)
  have ha := Nat.mul_le_mul_left P ht
  unfold price at ha
  grind

end Ternary.Chart.CometPeak
