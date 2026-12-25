import Ternary.DrakeVariance

/-! The weighted rank polynomial has its maximum above the short tail at half rank. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
def Z (d k : Nat) := G d k * (d+29)^k * (d+33)^(d-k)

private theorem increase (d k : Nat) (a : 65 ≤ k) (b : 2*k+2 ≤ d) :
    G d k*(d+33) ≤ G d (k+1)*(d+29) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le a
  unfold G
  grind

private theorem decrease (d k : Nat) (a : 65 ≤ k) (b : d ≤ 2*k+1) :
    G d (k+1)*(d+29) ≤ G d k*(d+33) := by
  have := Nat.mul_le_mul_right (288*(k-65)+15004) b
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_sub_cancel_left] at *
  unfold G
  grind

theorem ascend (d k : Nat) (a : 65 ≤ k) (b : 2*k+2 ≤ d) :
    Z d k ≤ Z d (k+1) := by
  have := Nat.mul_le_mul_right ((d+29)^k * (d+33)^(d-(k+1))) (increase d k a b)
  unfold Z
  rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ (d+33), Nat.pow_succ (d+29)]
  grind

theorem descend (d k : Nat) (a : 65 ≤ k) (b : d ≤ 2*k+1) (c : k<d) :
    Z d (k+1) ≤ Z d k := by
  have := Nat.mul_le_mul_right ((d+29)^k * (d+33)^(d-(k+1))) (decrease d k a b)
  unfold Z
  rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ (d+33), Nat.pow_succ (d+29)]
  grind

theorem max_at_half {d k : Nat} (hd : 1000≤d) (ha : 65≤k) (hb : k≤d) :
    Z d k ≤ Z d (d/2) := by
  rcases Nat.le_total k (d/2) with h | h
  · suffices ∀ r, k≤r → r≤d/2 → Z d k ≤ Z d r from this (d/2) h (Nat.le_refl _)
    intro r lo hi
    induction lo with
    | refl => exact Nat.le_refl _
    | @step r hr ih =>
      exact Nat.le_trans (ih (by omega)) (ascend d r (Nat.le_trans ha hr) (by omega))
  · induction h with
    | refl => exact Nat.le_refl _
    | @step k hk ih =>
      have hu : d/2≤k := hk
      have hi : 65≤k := Nat.le_trans (show 65≤d/2 by omega) hk
      exact Nat.le_trans (descend d k hi (by omega) hb) (ih hi (by omega))

end Ternary.Drake
