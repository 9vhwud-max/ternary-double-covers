import Ternary.CrossReturn

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

open Boost

theorem price_cap (L : List (Box d)) (x : Window d) :
    send L 4 x + 4 * light L x ≤ 4 * count L x := by
  have a : light L x = total (atPoint L x) (fun b => if pairs b ≤ 3 then 1 else 0) := by
    unfold light
    induction L with
    | nil => rfl
    | cons b t ih =>
      have q : oddHit x b = 0 ∨ oddHit x b = 1 := by unfold oddHit; omega
      unfold atPoint at *
      rcases q with q|q <;> simp [total_cons,Boost.low,q,ih]
  rw [a,←point_size]
  unfold send flow
  rw [←total_scale,←total_plus,←total_const]
  apply total_le
  intro b _
  unfold give ticket
  by_cases h : 4 ≤ pairs b
  · rw [ite_eq_left h,ite_eq_right (by omega : ¬ pairs b ≤ 3)]
    by_cases p : deg L x = 1
    · simp [p,show 2 ≤ pairs b by omega]
    by_cases q : deg L x = 2
    · rw [q];by_cases t : Thin L x <;> simp [t,show 3 ≤ pairs b by omega]
    simp [p,q]
  rw [ite_eq_right h]; split <;> omega

theorem no_send (h : 3 ≤ deg L x) (k : Nat) : send L k x = 0 := by
  unfold send flow
  have a (b : Box d) : give L b x = 0 := by
    simp [give,ticket,show deg L x ≠ 1 by omega,show deg L x ≠ 2 by omega]
  simp [a,total_const]

theorem balance (cov : Double L) (x : Window d) :
    4*(6 + bonus L x + tallyRate L x + sumI (fun i => Boost.hits L i x) +
      sumI (fun i => topup L i x)) + send L 4 x ≤
    4*(6*count L x + received (Boost.hits L) x + received (topup L) x) +
      due L x + takeIn L 4 x := by
  have a := alloc L x
  have u : sumI (fun i => topup L i x) = (2 - light L x) * deg L x := sumI_mul _ _
  have w := price_cap L x
  unfold bonus
  by_cases z : count L x = 0
  · have := hole_price cov z
    have f : deg L x = 0 := by
      have g (i) : bit L x i = 0 := by simp [bit,z]
      rw [deg,funext g,sumI_zero]
    rw [f,Nat.mul_zero] at u; omega
  have h : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  by_cases m : light L x = 0
  · rw [m] at u
    by_cases j : 3 ≤ deg L x
    · have := no_send j 4; unfold due; omega
    omega
  have e := light_small cov m
  by_cases v : light L x = 1
  · rw [v] at u
    by_cases j : 3 ≤ deg L x
    · have := no_send j 4; omega
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : 2 ≤ light L x)] at u; omega

noncomputable def bill (L : List (Box d)) := census 1 1 (due L)

theorem income (cov : Double L) :
    24 * 4^d + 4 * (2^d * total L rate + Boost.gain L) ≤ 24 * (2^d * L.length) + Cross.bill L := by
  have full : census 1 1 (tallyRate L) = 2^d * total L rate := by
    unfold tallyRate
    rw [census_total 1 1 L (fun y b => oddHit y b * rate b)]
    simp only [Nat.mul_comm (oddHit _ _) (rate _),census_mul,odd_count,
      Nat.mul_comm (rate _) (2^d),total_scale]
  have a := census_mono 1 1 (balance cov)
  rw [census_add,census_mul,census_add,census_add,census_add,census_add,census_const,
    full,census_add,census_add,census_mul,census_add,census_add,census_mul,census_count,
    zero_sum] at a
  rw [show 1 + 3*1 = 4 by rfl] at a
  have := recv (Boost.hits L)
  have := recv (topup L)
  unfold Boost.gain Cross.bill
  omega

theorem credit_gain (cov : Double L) (h : Index L C) :
    8 * total C (Free.volume L) + 4 * (2^d * total L rate + Boost.gain L) ≤
      4 * credit L C + Cross.bill L := by
  have := Cross.income cov
  have := conservation cov h
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
