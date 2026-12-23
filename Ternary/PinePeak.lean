import Ternary.PineCharge

/-! The two pointwise inequalities. The light one uses two squares and a strictly positive residual. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

def roof (l k : Nat) :=
  max (240*((3*l+5)^2+6*(3*l+5)*k+36*k^2)) (17100*k^2)

theorem low (l k q u r : Nat) (hr : q+u ≤ r) :
    171*(15*l*(4*(q+(q+u))) + 30*(q*(2*k+1)) +
      (180*(k*q)+168*q+100*0^2) + 100*u) ≤
    roof l k + 171*(30*(q*(3*r)) + 290*q^2 + 100*(u*(q+u))) := by
  have h1 := twice (3*(76*q+19*u)) (12*(3*l+5+6*k))
  have h2 := twice (4*(3*l+5)) (3*(8*k+19*u))
  have h3 := Nat.mul_le_mul_left q hr
  have h4 : 240*((3*l+5)^2+6*(3*l+5)*k+36*k^2) ≤ roof l k := Nat.le_max_left _ _
  have h5 : 0 ≤ u^2 := Nat.zero_le _
  grind

theorem high (l k a t : Nat) (ht : a+t ≤ k) :
    171*(15*l*(5*a) + 100*t^2 + 100*(a*(k-a))) ≤ roof l k := by
  have h1 : 171*(75*l*k) ≤ roof l k := by
    apply Nat.le_trans _ (Nat.le_max_left _ _)
    have := twice l (2*k)
    grind
  have h2 : 17100*k^2 ≤ roof l k := Nat.le_max_right _ _
  have hw : t^2 ≤ (k-a)^2 := Nat.pow_le_pow_left (by omega) 2
  have hka : a+(k-a)=k := by omega
  have h0 : 171*(15*l*(5*a) + 100*t^2 + 100*(a*(k-a))) ≤
      171*(75*l*a + 100*k*(k-a)) := by
    have := congrArg (· * (k-a)) hka
    grind
  apply Nat.le_trans h0
  rcases Nat.le_total (75*l) (100*k) with h | h
  · have h3 := Nat.mul_le_mul_right a h
    have := congrArg (100*k * ·) hka
    grind
  · have h3 := Nat.mul_le_mul_right (k-a) h
    have := congrArg (75*l * ·) hka
    grind

def clipped (l k : Nat) := if k = 0 then 0 else roof l k

theorem bound_one (l : Nat) (h : Double L) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    171 * (15*l*tariff L c + 30*(goodN L c*(2*pairs b+1)) +
      (180*(pairs b * goodN L c) + 168*goodN L c + 100*(excluded L c b)^2) + 100*paid L c b) ≤
    clipped l (pairs b) + 171*(30*(goodN L c*(3*prodN (units L c))) + 290*(goodN L c)^2 + 100*owed L c b) := by
  by_cases hzero : pairs b = 0
  · have hk := pair_allowance L c b hb
    have hc := count_sum L c
    simp [hzero,show count L c = 0 by omega,show goodN L c = 0 by omega,
      show wide L c = 0 by omega, show excluded L c b = 0 by omega,tariff,paid,owed,clipped]
  rw [clipped, ite_eq_right hzero]
  by_cases hn : (units L c).length = 2
  · have hz : excluded L c b = 0 := by simp only [excluded, ex, hn, ite_true, Nat.mul_zero, sumI_zero]
    have hc := light_count h c hn
    rw [count_sum] at hc
    simp only [tariff,paid,owed,hn,ite_true,hz,count_sum]
    exact low _ _ _ _ _ hc
  · have hg : goodN L c = 0 := by
      have he (i : Fin d) : good L c i = 0 := by
        have := good_bit L c i
        by_cases hi : good L c i = 1
        · exact (hn (Square.good_shape (Square.good_prod h c i hi)).1).elim
        omega
      rw [goodN,funext he,sumI_zero]
    simpa [tariff,paid,owed,hn,hg] using high l _ _ _ (pair_allowance L c b hb)

theorem bound_unit (l : Nat) (h : Double L) (c : Window d) :
    171 * (15*l*(tariff L c*(units L c).length) + 30*(goodN L c*incident (units L c)) +
      gains L c + 100*total (units L c) (paid L c)) ≤
    total (units L c) (fun b => clipped l (pairs b)) +
      171*(30*(goodN L c*(3*(units L c).length * prodN (units L c))) +
        losses L c + 100*total (units L c) (owed L c)) := by
  have hz := total_le _ _ _ (bound_one l h c)
  unfold gains losses incident
  simp only [total_scale, total_plus] at hz ⊢
  have he := total_const (units L c) (tariff L c)
  have hr := total_const (units L c) (prodN (units L c))
  rw [he,hr] at hz
  grind

theorem weighted (l P Q : Nat) (h : Double L) :
    123120*l*Q*(P+3*Q)^d ≤
    total L (fun b => (61560*l*Q+P*clipped l (pairs b))*((2*Q)^pairs b*(P+Q)^(d-pairs b))) := by
  have hu := census_mono P Q (bound_unit l h)
  simp only [census_add,census_mul] at hu
  have hc := compare_all P Q h
  have hm := moments P Q h
  have ht := pool P Q h
  have hr : 2565*l*census P Q (fun c => tariff L c*(units L c).length) ≤
      census P Q (fun c => total (units L c) (fun b => clipped l (pairs b))) := by
    grind
  rw [← unit_cost P Q L (fun b => 61560*l*Q + P*clipped l (pairs b))]
  simp only [total_plus,total_const,total_scale,census_add,census_mul]
  have he := Nat.mul_le_mul_left (2565*l) (charge P Q h)
  have ha := Nat.mul_le_mul_left P hr
  grind

end Ternary.Chart.Pine
