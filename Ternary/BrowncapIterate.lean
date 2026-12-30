import Ternary.BrowncapDiscount

/-! Iterating the same price for a quarter scale of extensions. -/
namespace Ternary.Browncap
open Cycle Lift
set_option maxHeartbeats 6490000
set_option maxRecDepth 6496

open Wrenlet Kingrail

theorem iterate (h y n t : Nat) (o : 32 ≤ y)
    (v : Budget (2^(h+1)) y (t*(y-32)) n) :
    Budget (2^(h+1)) y 0 (n+t*D (h+1)) := by
  induction t generalizing n with
  | zero => simpa using v
  | succ t ih =>
    rw [Nat.succ_mul] at v
    rw [Nat.succ_mul,show n+(t*D (h+1)+D (h+1)) = n+D (h+1)+t*D (h+1) by omega]
    exact ih _ (spend h y n _ o v)

/-- A uniform estimate in a specified dimension, with explicit denominator. -/
def AtMost (H x n : Nat) : Prop :=
  ∃ e, Realized n (2^n+e) ∧ 16*H*e ≤ x*2^n

theorem block_step {x y h t n : Nat} (s : 4*t = 2^(h+1))
    (o : 32 ≤ y) (q : 4*x+32 ≤ 5*y)
    (a : AtMost (2^(h+1)) x n) :
    AtMost (2^(h+1)) y (n+t*D (h+1)) := by
  let H := 2^(h+1)
  have pos : 0 < H := Nat.pow_pos (by decide)
  have m : x*H ≤ y*H+t*(y-32) := by
    have z : 4*x ≤ 4*y+(y-32) := by omega
    calc
      x*H = t*(4*x) := by unfold H; rw [←s]; grind
      _ ≤ t*(4*y+(y-32)) := Nat.mul_le_mul_left _ z
      _ = _ := by unfold H; rw [←s]; grind
  obtain ⟨e,f,k⟩ := a
  have b : Budget H y (t*(y-32)) n := by
    refine ⟨e,f,?_⟩
    calc
      _ = H*(16*H*e) := by grind
      _ ≤ H*(x*2^n) := Nat.mul_le_mul_left _ k
      _ = x*H*2^n := by grind
      _ ≤ _ := Nat.mul_le_mul_right _ m
  obtain ⟨e',f',k'⟩ := iterate h y n t o b
  refine ⟨e',f',Nat.le_of_mul_le_mul_left ?_ pos⟩
  rw [Nat.add_zero] at k'
  change H*(16*H*e') ≤ H*(y*_)
  rw [show H*(16*H*e') = 16*H*H*e' by grind, ←Nat.mul_assoc H y,Nat.mul_comm H y]
  exact k'

end Ternary.Browncap
