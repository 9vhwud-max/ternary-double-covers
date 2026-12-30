import Ternary.SnowbirdPrices

/-! Spending one mixed cover at a prescribed target price. -/
namespace Ternary.Browncap
open Cycle Lift
set_option maxHeartbeats 6490000
set_option maxRecDepth 6496

open Wrenlet Kingrail

/-- One price comparison expressed entirely in unnormalised counts. -/
theorem discount {H y A b r c e N u : Nat}
    (size : c+r=A)
    (price : 16*H*H*b+(y-32)*A ≤ y*H*r)
    (budget : 16*H*H*e ≤ (y*H+(u+(y-32)))*N) :
    16*H*H*(c*e+b*N) ≤ (y*H+u)*(N*A) := by
  have p : 16*H*H*b+(y-32)*c ≤ y*H*r := by
    have m := Nat.mul_le_mul_left (y-32) (show c≤A by omega)
    omega
  calc
    _ = c*(16*H*H*e)+(16*H*H*b)*N := by grind
    _ ≤ c*((y*H+(u+(y-32)))*N)+(16*H*H*b)*N :=
      Nat.add_le_add (Nat.mul_le_mul_left _ budget) (Nat.le_refl _)
    _ = (y*H+u)*(N*c)+(16*H*H*b+(y-32)*c)*N := by grind
    _ ≤ (y*H+u)*(N*c)+(y*H*r)*N :=
      Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ p)
    _ ≤ (y*H+u)*(N*c)+((y*H+u)*r)*N :=
      Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    _ = _ := by rw [←size]; grind

def Budget (H y u n : Nat) : Prop :=
  ∃ e, Realized n (2^n+e) ∧ 16*H*H*e ≤ (y*H+u)*2^n

theorem spend (h y n u : Nat) (o : 32 ≤ y)
    (v : Budget (2^(h+1)) y (u+(y-32)) n) :
    Budget (2^(h+1)) y u (n+D (h+1)) := by
  obtain ⟨e,f,k⟩ := v
  obtain ⟨r,b,g,p⟩ := Snowbird.step_price h y o
  obtain ⟨c,a,z⟩ := update g f
  refine ⟨_,z,?_⟩
  rw [Nat.pow_add 2 n]
  exact discount a p k

end Ternary.Browncap
