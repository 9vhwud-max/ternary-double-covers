import Ternary.VeeryFee

/-! A denominator-free Cauchy inequality. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem cross_price {a b u v t : Nat} (p : t ≤ a*u) (q : t ≤ b*v) :
    2*t ≤ a*v+b*u := by
  rcases Nat.le_total a b with x|x <;> rcases Nat.le_total u v with y|y
  · have := Nat.mul_le_mul_left a y
    have := Nat.mul_le_mul_right u x
    omega
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le x
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le y
    simp only [Nat.mul_add,Nat.add_mul] at p q ⊢
    omega
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le x
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le y
    simp only [Nat.mul_add,Nat.add_mul] at p q ⊢
    omega
  · have := Nat.mul_le_mul_left b y
    have := Nat.mul_le_mul_right v x
    omega

theorem reciprocal_sum {A : List Nat} {H w : Nat → Nat} {t : Nat}
    (v : ∀ i ∈ A, t ≤ H i * w i) :
    A.length * A.length * t ≤ total A H * total A w := by
  have g (i : Nat) (hi : i ∈ A) :=
    total_le A _ _ (fun j hj => cross_price (v i hi) (v j hj))
  have h := total_le A _ _ g
  simp only [total_plus,total_const,total_scale,sum_rhs] at h
  grind

theorem aggregate_fee {H : Nat → Nat} (h : Covers L r b H) :
    bridges r b * bridges r b * 2^d ≤ total (axes r b) H * market L r b := by
  rw [← axes_len]
  exact reciprocal_sum (fun i _ => reciprocal h i)

end Ternary.Veery
