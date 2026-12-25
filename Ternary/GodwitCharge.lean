import Ternary.GodwitSplit

/-! A strict charge per occurrence when extending a fivefold triple. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

variable {R : Box d → Nat}

/-- A unit is one half of the demand of a deficient three-coordinate face. -/
theorem Fan.bound (H : Fan L F R l i j k) :
    4*due L F R l i j k ≤ 5*total L R := by
  have a := bill_cap (score L F R l i j)
  have b := bill_cap (score L F R l i k)
  have c := bill_cap (score L F R l j k)
  by_cases q : total L R≤4
  · by_cases e : ∀ x y : Z, x≠y → 6≤total L (layer F R l x) → 6≤total L (layer F R l y) → False
    · have := H.light q e; omega
    apply Nat.le_of_not_lt; intro bad
    apply e; intro x y h r s
    obtain ⟨z,zx,yz⟩ : ∃ z : Z, z≠x ∧ y≠z :=
      (by decide : ∀ x y : Z, x≠y → ∃ z : Z, z≠x ∧ y≠z) x y h
    have t := layer_mass L H.f H.r
    rw [perm3 _ h.symm zx yz,H.old.size] at t
    have m := (H.even z).not_one
    unfold due at bad
    have g : total L R=4 := by omega
    have f : bill (score L F R l i j)=2 := by omega
    have f' : bill (score L F R l i k)=2 := by omega
    have f'' : bill (score L F R l j k)=2 := by omega
    by_cases p : total L (layer F R l x)=6
    · exact H.separate q h.symm zx yz p s f f' f''
    exact H.separate q h yz.symm zx.symm (by omega) r f f' f''
  unfold due; omega

end Ternary.Godwit
