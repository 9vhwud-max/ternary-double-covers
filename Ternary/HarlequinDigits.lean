import Ternary.MaskedowlSeat

/-! Congruence modulo a power of two with natural witnesses. -/
namespace Ternary.Harlequin
open Cycle Lift
set_option maxHeartbeats 6400000
set_option maxRecDepth 6406

variable {i k x y z w : Nat}

/-- Congruence modulo 2^k, with nonnegative witnesses on both sides. -/
def Same (k x y : Nat) : Prop := ∃ a b : Nat, x + 2^k*a = y + 2^k*b

theorem reflex (k x : Nat) : Same k x x := ⟨0,0,rfl⟩

theorem swap (h : Same k x y) : Same k y x := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,e.symm⟩

theorem plus (u : Same k x y) (v : Same k z w) :
    Same k (x+z) (y+w) := by
  obtain ⟨a,b,e⟩ := u
  obtain ⟨c,d,f⟩ := v
  exact ⟨a+c,b+d,by rw [Nat.mul_add,Nat.mul_add]; omega⟩

theorem zero_place (x y : Nat) : Same 0 x y :=
  ⟨y,x,by simp [Nat.add_comm]⟩

theorem narrow (u : Same k x y) (e : i≤k) : Same i x y := by
  obtain ⟨a,b,h⟩ := u
  obtain ⟨t,m⟩ := Nat.exists_eq_add_of_le e
  rw [m,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc (2^i)] at h
  exact ⟨2^t*a,2^t*b,h⟩

theorem strip (u : Same k (x+z) (y+w)) (v : Same k z w) :
    Same k x y := by
  obtain ⟨a,b,e⟩ := u
  obtain ⟨c,d,f⟩ := v
  exact ⟨a+d,b+c,by rw [Nat.mul_add,Nat.mul_add]; omega⟩

theorem strip_first (u : Same k (x+z) (y+w)) (v : Same k x y) :
    Same k z w := by
  rw [Nat.add_comm x z,Nat.add_comm y w] at u
  exact strip u v

theorem by_residue (e : x % 2^k = y % 2^k) : Same k x y := by
  have b := Nat.mod_add_div x (2^k)
  have c := Nat.mod_add_div y (2^k)
  exact ⟨y/2^k,x/2^k,by omega⟩

end Ternary.Harlequin
