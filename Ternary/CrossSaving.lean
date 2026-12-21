import Ternary.CrossPool

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

def doubles (L : List (Box d)) := total L (fun b => if pairs b = 2 then 1 else 0)

noncomputable def mids (L : List (Box d)) := census 1 1 (extra L)

noncomputable def bonusAll (L : List (Box d)) :=
  max (4 * Boost.gain L) (2 * (2^d * doubles L) + mids L)

theorem walk_fee (L : List (Box d)) :
    census 1 1 (fun x => total (atPoint L x) fee) =
      4 * (2^d * total L rate) + 2 * (2^d * doubles L) := by
  have full (x : Window d) :
      total (atPoint L x) fee = total L (fun b => oddHit x b * fee b) := by
    induction L with
    | nil => rfl
    | cons b t ih =>
      have q : oddHit x b = 0 ∨ oddHit x b = 1 := by unfold oddHit; omega
      unfold atPoint at *
      rcases q with q|q <;> simp [total_cons,q,ih]
  have k : total L fee = 4 * total L rate + 2 * doubles L := by
    unfold doubles
    rw [←total_scale,←total_scale,←total_plus]
    apply congrArg (total _); funext b; unfold fee; split <;> rfl
  rw [funext full,census_total 1 1 L (fun y b => oddHit y b * fee b)]
  simp only [Nat.mul_comm (oddHit _ _) (fee _),census_mul,odd_count,
    Nat.mul_comm (fee _) (2^d),total_scale,k,Nat.mul_add,Nat.mul_left_comm (2^d) 4,
    Nat.mul_left_comm (2^d) 2]

theorem both (cov : Double L) :
    24 * 4^d + 4 * (2^d * total L rate) + bonusAll L ≤
      24 * (2^d * L.length) + Cross.bill L := by
  have h := census_mono 1 1 (pool cov)
  rw [census_add,census_add,census_add,census_add,census_const,census_mul,
    walk_fee,census_add,census_add,census_add,census_mul,census_count,census_mul,zero_sum] at h
  rw [show 1+3*1=4 by rfl] at h
  have a := cover cov
  unfold holes at a
  have u := Cross.income cov
  unfold bonusAll mids Cross.bill
  unfold Cross.bill at u
  omega

theorem clearing (cov : Double L) (h : Index L C) :
    8 * total C (Free.volume L) + 4 * (2^d * total L rate) + bonusAll L ≤
      4 * credit L C + Cross.bill L := by
  have := both cov
  have := conservation cov h
  omega

theorem compensated (cov : Double L) (h : Index L C)
    (e : Cross.bill L ≤ 4 * (2^d * total L rate) + bonusAll L) :
    2 * total C (Free.volume L) ≤ credit L C ∧ 2^d ≤ L.length := by
  have q := clearing cov h
  exact ⟨by omega,(Free.compensated cov h (by omega)).1⟩

theorem strict (cov : Double L) (bad : L.length < 2^d) :
    2^d * (24 * (2^d - L.length) + 72) < Cross.bill L := by
  have nd := dimension cov bad
  have f := minimum cov nd
  have u := both cov
  have t : 24 * 4^d = 2^d * (24 * (2^d - L.length)) + 24 * (2^d * L.length) := by
    rw [Nat.mul_left_comm (2^d) 24,←Nat.mul_add,←Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt bad),
      ←Nat.mul_pow,show 2*2=4 by decide]
  rw [t] at u
  rw [Nat.mul_add]
  by_cases v : total L rate ≤ 18
  · have := Boost.strict_gain cov nd v
    have := Nat.mul_le_mul_left (2^d) f
    unfold bonusAll at u; omega
  have := Nat.mul_lt_mul_of_pos_left (show 18 < total L rate by omega) (Nat.two_pow_pos d)
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
