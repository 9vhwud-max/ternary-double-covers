import Ternary.ShrikeMean

/-! Away from the short tail the rank maximum is at one of the two central ranks. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
def Z (d k : Nat) := G d k * (d+73)^k * (d+77)^(d-k)

private theorem increase (d k : Nat) (hd : 2000≤d) (a : 128 ≤ k) (b : 2*k+2 ≤ d) :
    G d k*(d+77) ≤ G d (k+1)*(d+73) := by
  unfold G
  by_cases he : 2*k+7 ≤ d
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [show 2*k+7+x-k=k+7+x by omega,show 2*k+7+x-(k+1)=k+6+x by omega]
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le a
    grind
  have hy : 400≤k := by omega
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [show 2*k+2+x-k=k+2+x by omega,show 2*k+2+x-(k+1)=k+1+x by omega]
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hy
  grind

private theorem decrease (d k : Nat) (_a : 128 ≤ k) (b : d ≤ 2*k) (c : k<d) :
    G d (k+1)*(d+73) ≤ G d k*(d+77) := by
  unfold G
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤d by omega)
  rw [show k+1+n-(k+1)=n by omega,show k+1+n-k=1+n by omega]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show n+1≤k by omega)
  have := Nat.mul_le_mul_left z (show 40≤n+z by omega)
  grind

theorem ascend (d k : Nat) (hd : 2000 ≤ d) (a : 128 ≤ k) (b : 2*k+2 ≤ d) :
    Z d k ≤ Z d (k+1) := by
  have := Nat.mul_le_mul_right ((d+73)^k * (d+77)^(d-(k+1))) (increase d k hd a b)
  unfold Z
  rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ (d+77), Nat.pow_succ (d+73)]
  grind

theorem descend (d k : Nat) (a : 128 ≤ k) (b : d ≤ 2*k) (c : k<d) :
    Z d (k+1) ≤ Z d k := by
  have := Nat.mul_le_mul_right ((d+73)^k * (d+77)^(d-(k+1))) (decrease d k a b c)
  unfold Z
  rw [show d-k=d-(k+1)+1 by omega,Nat.pow_succ (d+77), Nat.pow_succ (d+73)]
  grind

theorem middle_rank {d k : Nat} (hd : 2000≤d) (ha : 128≤k) (hb : k≤d) :
    Z d k ≤ Z d (d/2) ∨ Z d k ≤ Z d ((d+1)/2) := by
  by_cases h : k ≤ d/2
  · left
    suffices ∀ r, k≤r → r≤d/2 → Z d k ≤ Z d r from this (d/2) h (Nat.le_refl _)
    intro r lo hi
    induction lo with
    | refl => exact Nat.le_refl _
    | @step r hr ih =>
      exact Nat.le_trans (ih (by omega)) (ascend d r hd (Nat.le_trans ha hr) (by omega))
  right
  have ht : (d+1)/2≤k := by omega
  clear ha h
  induction ht with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
    have hu : (d+1)/2≤k := hk
    exact Nat.le_trans (descend d k (by omega) (by omega) hb) (ih (by omega))

end Ternary.Shrike
