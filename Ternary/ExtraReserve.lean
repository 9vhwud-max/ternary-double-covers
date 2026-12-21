import Ternary.RiseMix

namespace Ternary.Active.Refine.Foot.Offset.Free.Spare
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

open Boost Cross

/-- Retain heavy excess above the larger of two and the low-rank census.
At degrees 0 and 1 return additional credit for unspent high tickets. -/
noncomputable def kept (L : List (Box d)) (x : Window d) :=
  if count L x = 0 then 0 else
    (16 * (count L x - max 2 (light L x)) - 8 * (deg L x - 5)) +
    4 * (2 - light L x) * (2 - deg L x)

noncomputable def bank (L : List (Box d)) := census 1 1 (kept L)

theorem point (cov : Double L) (x : Window d) :
    4*(6 + bonus L x + tallyRate L x + sumI (fun i => Boost.hits L i x) +
      sumI (fun i => topup L i x)) + send L 4 x + kept L x ≤
    4*(6*count L x + received (Boost.hits L) x + received (topup L) x) +
      Cross.due L x + takeIn L 4 x := by
  by_cases u : count L x = 0
  · rw [show kept L x = 0 from ite_eq_left u,Nat.add_zero]
    exact Cross.balance cov x
  rw [kept,ite_eq_right u]
  have a := alloc L x
  have top : sumI (fun i => topup L i x) = (2 - light L x) * deg L x := sumI_mul _ _
  have w := price_cap L x
  unfold bonus
  have h : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  by_cases m : light L x = 0
  · rw [m] at top ⊢
    by_cases j : 3 ≤ deg L x
    · have := no_send j 4; unfold Cross.due; omega
    omega
  have e := light_small cov m
  by_cases v : light L x = 1
  · rw [v] at top ⊢
    by_cases j : 3 ≤ deg L x
    · have := no_send j 4; omega
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : 2 ≤ light L x)] at top ⊢; omega

theorem reserve (cov : Double L) :
    24 * 4^d + 4 * (2^d * total L rate + Boost.gain L) + bank L ≤ 24 * (2^d * L.length) + Cross.bill L := by
  have full : census 1 1 (tallyRate L) = 2^d * total L rate := by
    unfold tallyRate
    rw [census_total 1 1 L (fun y b => oddHit y b * rate b)]
    simp only [Nat.mul_comm (oddHit _ _) (rate _),census_mul,odd_count,
      Nat.mul_comm (rate _) (2^d),total_scale]
  have a := census_mono 1 1 (point cov)
  rw [census_add,census_add,census_mul,census_add,census_add,census_add,census_add,census_const,
    full,census_add,census_add,census_mul,census_add,census_add,census_mul,census_count,
    zero_sum] at a
  rw [show 1 + 3*1 = 4 by rfl] at a
  have := recv (Boost.hits L)
  have := recv (topup L)
  unfold Boost.gain Cross.bill bank
  omega

variable {C : List (Dual.Pair d)}

theorem clearing (cov : Double L) (h : Index L C) :
    8 * total C (Free.volume L) + 4 * (2^d * total L rate) +
      max (Cross.bonusAll L) (4 * Boost.gain L + bank L) ≤
    4 * Free.credit L C + Cross.bill L := by
  have := reserve cov
  have := Cross.both cov
  have := conservation cov h
  omega

theorem paid (cov : Double L) (h : Index L C)
    (pay : Cross.bill L ≤ 4 * (2^d * total L rate) +
      max (Cross.bonusAll L) (4 * Boost.gain L + bank L)) :
    2 * total C (Free.volume L) ≤ Free.credit L C ∧ 2^d ≤ L.length := by
  have := clearing cov h
  exact ⟨by omega,(Free.compensated cov h (by omega)).1⟩

theorem required (cov : Double L) (bad : L.length < 2^d) (idx : Cross.Lists L C) :
    2^d * (96 * (2^d - L.length) + 288) + 16 * Rise.bump d + 4 * bank L ≤
      2^d * (C.length + total C (slot L)) := by
  have f := Rise.floor cov (Dual.dimension cov bad)
  have r := reserve cov
  have t := Cross.budget cov idx
  have p := Cross.cap L C
  have a := Nat.mul_le_mul_left (2^d) (Nat.le_of_lt bad)
  rw [←Nat.mul_pow,show 2*2=4 by decide] at a
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 96,Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem nine {L : List (Box 9)} (cov : Double L) (bad : L.length < 512)
    {D : List (Dual.Pair 9)} (idx : Cross.Lists L D) :
    50768 + bank L ≤ 128 * (D.length + total D (slot L)) ∧
      (D.length ≤ 199 → bank L ≤ 176) := by
  have q := required cov bad idx
  rw [show Rise.bump 9 = 404 by rfl] at q
  have l : total D (slot L) ≤ total D (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at l; omega

end Ternary.Active.Refine.Foot.Offset.Free.Spare
