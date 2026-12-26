import Ternary.TropicbirdUnscaled

/-! Reimbursement according to the actual contact set. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Each donor has its own denominator; no fractional arithmetic is needed. -/
def share (r : Point d) (b : Box d) (e : Item d) :=
  2^(d-bridges r e.1) * edge r b e.1

def funded (L : List (Item d)) (r : Point d) (a : Item d) :=
  units a * total L (share r a.1)

def active (r : Point d) (e : Item d) := if matchesAt r e.1 = 1 then 1 else 0

theorem units_of_donor (q : Twice L) (r : Point d) (e : Item d) :
    weighted L (fun b => share r b e) ≤ 2^d * (2 * active r e) := by
  by_cases h : matchesAt r e.1 = 1
  · unfold share
    rw [wscale]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (column q r e.1))
    rw [active,ite_eq_left h,Nat.mul_one,Nat.mul_left_comm _ 2,← Nat.pow_add,
      Nat.sub_add_cancel (bridges_le _ _),Nat.mul_comm]
    exact Nat.le_refl _
  · simp [share,edge,h,wz]

theorem funding (q : Twice L) (r : Point d) :
    total L (funded L r) ≤ 2^d * (2 * total L (active r)) := by
  unfold funded
  simp only [← total_scale]
  rw [interchange]
  exact total_le _ _ _ (fun e _ => units_of_donor q r e)

/-- A local ceiling is required only for occurrences meeting the actual layer. -/
def Ceiling (L : List (Item d)) (r : Point d) (b : Box d) (n : Nat) :=
  ∀ e ∈ L, edge r b e.1 ≠ 0 → firstFee r e ≤ n

variable {n : Nat}

theorem floor_share (q : Ceiling L r b n) (he : e ∈ L) :
    2^d * (units e * edge r b e.1) ≤ n * share r b e := by
  by_cases h : edge r b e.1 = 0
  · simp [share,h]
  have t := q e he h
  have v : matchesAt r e.1 = 1 := by
    unfold edge at h
    split at h
    · assumption
    · contradiction
  rw [firstFee,ite_eq_left v] at t
  have y := Nat.mul_le_mul_right (share r b e) t
  apply Nat.le_trans _ y
  unfold share
  rw [Nat.mul_assoc (units e),← Nat.mul_assoc (2^_) (2^_),← Nat.pow_add,
    Nat.add_sub_of_le (bridges_le _ _),Nat.mul_left_comm (units e)]
  exact Nat.le_refl _

theorem dominant (h : Ceiling L r a.1 n) :
    2^d * (units a * grant L r a.1) ≤ n * funded L r a := by
  unfold grant weighted funded
  rw [Nat.mul_left_comm _ (units a),Nat.mul_left_comm n (units a),← total_scale,
    ← total_scale L (share r a.1)]
  exact Nat.mul_le_mul_left _ (total_le _ _ _ (fun e he => floor_share h he))

end Ternary.Tropicbird
