import Ternary.Revised
import Ternary.Moments

/-! A quadratic majorant using both compatibility inequalities.
All constants, including the tangent and the completion of the square,
are checked in natural-number arithmetic. -/
namespace Ternary.Chart
open Lower

private theorem twice (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h; grind

theorem low_score (l k r q : Nat) (h1 : q ≤ r) (h2 : r ≤ k) :
    3492*l*(12*r+20*q) + 75660*(q*(2*k+1)) + 2328*(31*(k*q)+27*q) ≤
      (96*l+192*k+119)^2 + 75660*(q*(3*r)) + 2328*(48*q^2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h1
  by_cases h : 36*l ≤ 195*q
  · have := Nat.mul_le_mul_right m h
    have := twice (96*l+192*k+119) (582*q)
    grind
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 195*q ≤ 36*l by omega)
    have he : 582*q + (192*m+2*w) ≤ 96*l+192*(q+m+n)+119 := by omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le he
    have hy := twice (192*m) (2*w)
    have hm := congrArg (· * m) hw
    have ha := congrArg (· * q) hz
    rw [hz]
    grind

theorem high_score (l k : Nat) :
    3492*l*(21*k) ≤ (96*l+192*k+119)^2 := by
  have := twice (96*l) (192*k)
  grind

variable {d : Nat} {L : List (Box d)}

def price (L : List (Box d)) (c : Window d) (b : Box d) :=
  if (units L c).length = 2 then 12*prodN (units L c)+20*goodN L c else 21*pairs b

theorem at_unit (h : Double L) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    3492*(d+1)*price L c b + 75660*(goodN L c*(2*pairs b+1)) +
      2328*(31*(pairs b*goodN L c)+27*goodN L c) ≤
    (96*(d+1)+192*pairs b+119)^2 + 75660*(goodN L c*(3*prodN (units L c))) +
      2328*(48*(goodN L c)^2) := by
  have hg := good_le h c
  unfold price
  split
  · exact low_score _ _ _ _ hg (prod_le _ hb)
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
    simpa using high_score (d+1) (pairs b)

def momentA (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun b => 31*(pairs b*goodN L c)+27*goodN L c)

def momentB (L : List (Box d)) (c : Window d) :=
  total (units L c) (fun _ => 48*(goodN L c)^2)

theorem score_unit (h : Double L) (c : Window d) :
    3492*(d+1)*total (units L c) (price L c) +
    75660*(goodN L c * incident (units L c)) + 2328*momentA L c ≤
    total (units L c) (fun b => (96*(d+1)+192*pairs b+119)^2) +
    75660*(goodN L c * (3*(units L c).length * prodN (units L c))) + 2328*momentB L c := by
  have hh := total_le _ _ _ (at_unit h c)
  rw [total_plus, total_plus, total_scale, total_scale, total_scale, total_scale] at hh
  conv at hh => rhs; rw [total_plus, total_plus, total_const, total_scale]
  rw [incident, show 75660*(goodN L c * (3*(units L c).length * prodN (units L c))) =
    75660*(goodN L c*(3*prodN (units L c)))*(units L c).length by ac_rfl]
  exact hh

variable (P Q : Nat)

theorem moments
    (hr : total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + (d+1)*excluded L c b))) :
    census P Q (momentB L) ≤ census P Q (momentA L) +
      27*(d+1)*census P Q (fun c => total (units L c) (excluded L c)) := by
  have hs := total_le L _ _ (fun b hb => Cube.square_walk b L P Q hb)
  simp only [walk_add, walk_mul, total_plus, total_scale] at hs
  simp only [total_plus, total_scale, census_add, census_mul] at hr
  unfold momentA momentB
  simp only [total_plus, total_scale, census_add, census_mul]
  have ec := walk_total P Q L (fun b c => pairs b * goodN L c)
  simp only [walk_mul] at ec
  rw [walk_total P Q L (fun _ c => goodN L c ^ 2), ec] at hs
  grind

theorem square_weights (h : Double L)
    (hr : total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + (d+1)*excluded L c b))) :
    670464*(d+1)*Q*(P+3*Q)^d ≤
    total L (fun b => (335232*(d+1)*Q + P*(96*(d+1)+192*pairs b+119)^2) *
      ((2*Q)^pairs b * (P+Q)^(d-pairs b))) := by
  have hu := census_mono P Q (score_unit h)
  rw [census_add, census_add, census_mul, census_mul, census_mul] at hu
  conv at hu => rhs; rw [census_add, census_add, census_mul, census_mul]
  have hc := compare_all P Q h
  have hm := moments P Q hr
  have ht : 3492*(d+1)*census P Q (fun c => total (units L c) (price L c)) ≤
      census P Q (fun c => total (units L c) (fun b => (96*(d+1)+192*pairs b+119)^2)) +
      73332*(d+1)*census P Q (fun c => total (units L c) (excluded L c)) := by
    grind
  rw [← unit_cost P Q L (fun b => 335232*(d+1)*Q + P*(96*(d+1)+192*pairs b+119)^2)]
  simp only [total_plus, total_const, total_scale, census_add, census_mul]
  have he := Nat.mul_le_mul_left (3492*(d+1)) (revised P Q h)
  have ha := Nat.mul_le_mul_left P ht
  unfold price at ha
  grind

end Ternary.Chart
