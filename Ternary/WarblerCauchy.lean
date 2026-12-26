import Ternary.WarblerSquares

/-! Arbitrary weighted receipts from a common square-sum constraint. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Integer Cauchy bound on two functions of the same list. -/
def dot (A : List Nat) (u v : Nat → Nat) := total A fun i => u i * v i

theorem sq_amgm (u v : Nat) : 2*u*v ≤ u*u+v*v := by
  rcases Nat.le_total u v with t|t
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
    have : 0 ≤ z*z := Nat.zero_le _
    grind
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
    have : 0 ≤ z*z := Nat.zero_le _
    grind

theorem cauchy (A : List Nat) (u v : Nat → Nat) :
    dot A u v * dot A u v ≤ energy A u * energy A v := by
  have e (i j : Nat) :
      (2*(u i*v i))*(u j*v j) ≤ (u i*u i)*(v j*v j)+(v i*v i)*(u j*u j) := by
    have := sq_amgm (u i*v j) (v i*u j)
    grind
  have w (i : Nat) (_ : i ∈ A) := total_le A _ _ (fun j _ => e i j)
  have t := total_le A _ _ w
  simp only [total_plus,total_scale,sum_rhs] at t
  unfold dot energy
  grind

theorem loss_le (A : List Nat) (m : Nat) (x w : Nat → Nat) :
    m*total A w ≤ 2*dot A w x + dot A w (loss m x) := by
  have e (i : Nat) (_ : i ∈ A) : m * w i ≤ 2*(w i*x i) + w i*loss m x i := by
    have h := Nat.mul_le_mul_left (w i) (show m ≤ 2*x i+loss m x i by unfold loss; omega)
    grind
  simpa only [total_plus,total_scale,dot] using total_le A _ _ e

theorem weighted_loss {A : List Nat} {m : Nat} {x : Nat → Nat}
    (h : 5 * sqLoss A m x < 7*(m*m)) (w : Nat → Nat) :
    let g := m*total A w - 2*dot A w x
    5*(g*g) ≤ 7*(m*m)*energy A w := by
  have a := loss_le A m x w
  have b := cauchy A w (loss m x)
  have c := Nat.mul_le_mul_right (energy A w) (Nat.le_of_lt h)
  have u : m*total A w - 2*dot A w x ≤ dot A w (loss m x) := by omega
  have z := Nat.mul_le_mul u u
  unfold sqLoss at c
  dsimp only
  grind

end Ternary.Warbler
