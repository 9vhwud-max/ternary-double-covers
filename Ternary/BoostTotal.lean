import Ternary.BoostPoint

/-! The additional gain is obtained simultaneously at all windows. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Boost
open Dual Lower Chart SupportCode Joint
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Pair d)} {x : Window d}


theorem recv (f : Fin d → Window d → Nat) :
    census 1 1 (received f) ≤ census 1 1 (fun x => sumI (fun i => f i x)) := by
  have q (i : Fin d) :
      census 1 1 (fun x => if axis x i = none then sum3 (fun v => f i (child x i v)) else 0)
      ≤ census 1 1 (f i) := by
    have t := transport 1 1 i (f i)
    simp only [Nat.one_mul] at t
    rw [t]
    apply census_mono; intro x; split <;> omega
  have h := sumI_mono q
  rw [← census_sumI,← census_sumI] at h
  exact h

theorem stronger (cov : Double L) (idx : Index L D) :
    2^d * total L rate + gain L ≤ credit L D := by
  have full : census 1 1 (tallyRate L) = 2^d * total L rate := by
    unfold tallyRate
    rw [census_total 1 1 L (fun y b => oddHit y b * rate b)]
    simp only [Nat.mul_comm (oddHit _ _) (rate _),census_mul,odd_count,
      Nat.mul_comm (rate _) (2^d),total_scale]
  have e : census 1 1 (fun x => total D (billAt L x)) = total D (Free.volume L) := by
    clear idx
    induction D with
    | nil => simp [census_const]
    | cons p T ih =>
      simp only [total_cons,census_add,ih]
      rw [show (fun x => billAt L x p) = row L p from funext (fun x => actual L x p)]
      rfl
  have a := census_mono 1 1 (boost_price cov idx)
  rw [census_add,census_add,census_add,census_add,census_const,full,
    census_add,census_add,census_add,census_mul,census_count,census_mul,e] at a
  rw [show 1 + 3*1 = 4 by rfl] at a
  have h := recv (hits L)
  have t := recv (topup L)
  have := conservation cov idx
  unfold gain
  omega

theorem paired (cov : Double L) (idx : Index L D) :
    2^d * (96 * 2^d + 16 * total L rate) + 16 * gain L ≤
      2^d * (96 * L.length + D.length + total D (slot L)) := by
  have r (p : Pair d) : 32 * Free.volume L p ≤ 2^d * (1 + slot L p) := by
    have h := Free.capacity L p
    unfold slot; split
    · rw [Nat.mul_add,Nat.mul_one]; omega
    rename_i q; simpa using h.2 q
  have t := total_le D _ _ (fun p _ => r p)
  rw [total_scale,total_scale,total_plus,total_const,Nat.one_mul] at t
  have v := stronger cov idx
  have a := conservation cov idx
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^d) 96,
    Nat.mul_left_comm (2^d) 96,Nat.mul_left_comm (2^d) 16,
    ←Nat.mul_pow,show 2*2=4 by decide]
  rw [Nat.mul_add] at t
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Boost
