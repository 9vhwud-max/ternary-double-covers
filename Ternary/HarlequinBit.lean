import Ternary.HarlequinDigits

/-! Carrying, truncation and the bit of a changed root. -/
namespace Ternary.Harlequin
open Cycle Lift
set_option maxHeartbeats 6400000
set_option maxRecDepth 6406

variable {i k x y z w : Nat}

theorem paired (u : Same k x y) : Same (k+1) (2*x) (2*y) := by
  obtain ⟨a,b,e⟩ := u
  refine ⟨a,b, ?_⟩
  rw [Nat.pow_succ]
  grind

theorem halve (u : Same (k+1) (2*x) (2*y)) : Same k x y := by
  obtain ⟨a,b,e⟩ := u
  rw [Nat.pow_succ] at e
  refine ⟨a,b,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  grind

theorem blank (k x y : Nat) : Same k (2^k*x) (2^k*y) :=
  ⟨y,x, Nat.add_comm _ _⟩

theorem top_bit (u : Same (k+1) (2^k*(x%2)) (2^k*(y%2))) :
    x%2 = y%2 := by
  obtain ⟨a,b,e⟩ := u
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc (2^k),
      ←Nat.mul_add, ←Nat.mul_add] at e
  have w := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) e
  omega

theorem residue (u : Same k x y) : x%2^k = y%2^k := by
  obtain ⟨a,b,e⟩ := u
  have t := congrArg (fun w => w%2^k) e
  simpa using t

theorem cut {i : Nat} (u : Same i x y) (e : i≤k) :
    Same i (x%2^k) (y%2^k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
  have d : 2^i ∣ 2^(i+n) := ⟨2^n, Nat.pow_add _ _ _⟩
  apply by_residue
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d]
  exact residue u

end Ternary.Harlequin
