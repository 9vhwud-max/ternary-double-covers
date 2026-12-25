import Ternary.GrebeMean

/-! Rank monotonicity away from the short tail. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def Z (d k : Nat) := G d k * (d+11)^k * (d+15)^(d-k)

private theorem increase (d k : Nat) (hd : 410≤d) (a : 40 ≤ k) (b : 2*k+2 ≤ d) :
    G d k*(d+15) ≤ G d (k+1)*(d+11) := by
  unfold G
  by_cases he : d=2*k+2
  · subst d
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 204≤k by omega)
    grind
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2*k+3≤d by omega)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le a
  grind

private theorem decrease (d k : Nat) (_a : 40 ≤ k) (b : d ≤ 2*k+1) (c : k<d) :
    G d (k+1)*(d+11) ≤ G d k*(d+15) := by
  unfold G
  by_cases he : d=2*k+1
  · subst d
    grind
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k≤d by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show n≤k by omega)
  grind

theorem ascend (d k : Nat) (hd : 410 ≤ d) (a : 40 ≤ k) (b : 2*k+2 ≤ d) :
    Z d k ≤ Z d (k+1) := by
  have := Nat.mul_le_mul_right ((d+11)^k * (d+15)^(d-(k+1))) (increase d k hd a b)
  unfold Z
  rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ (d+15), Nat.pow_succ (d+11)]
  grind

theorem descend (d k : Nat) (a : 40 ≤ k) (b : d ≤ 2*k+1) (c : k<d) :
    Z d (k+1) ≤ Z d k := by
  have := Nat.mul_le_mul_right ((d+11)^k * (d+15)^(d-(k+1))) (decrease d k a b c)
  unfold Z
  rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ (d+15), Nat.pow_succ (d+11)]
  grind

theorem max_at_half {d k : Nat} (hd : 410≤d) (ha : 40≤k) (hb : k≤d) :
    Z d k ≤ Z d (d/2) := by
  rcases Nat.le_total k (d/2) with h | h
  · suffices ∀ r, k≤r → r≤d/2 → Z d k ≤ Z d r from this (d/2) h (Nat.le_refl _)
    intro r lo hi
    induction lo with
    | refl => exact Nat.le_refl _
    | @step r hr ih =>
      exact Nat.le_trans (ih (by omega)) (ascend d r hd (Nat.le_trans ha hr) (by omega))
  · induction h with
    | refl => exact Nat.le_refl _
    | @step k hk ih =>
      have hu : d/2≤k := hk
      have hi : 40≤k := Nat.le_trans (show 40≤d/2 by omega) hk
      exact Nat.le_trans (descend d k hi (by omega) hb) (ih hi (by omega))

end Ternary.Grebe
