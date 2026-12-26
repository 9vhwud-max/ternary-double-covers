import Ternary.WarblerValue

/-! A uniform quadratic estimate on the total tilted mass. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def energy (A : List Nat) (w : Nat → Nat) :=
  total A fun i => w i * w i

theorem norm_bound (q : Nat) (w : Nat → Nat) (h : matchesAt r b = 0) :
    let W := total (axes r b) w
    let Q := energy (axes r b) w
    norm q w r b * denom q ^ Q ≤ 2^(bridges r b) * middle q ^ W * top q ^ Q := by
  induction d with
  | zero => simp [norm,Tropicbird.mass,bridges,axes,energy]
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    have z := ih g
    dsimp only [energy] at z ⊢
    rw [norm_step _ _ e,axes,bridges]
    split
    · simp only [total_cons,Nat.pow_succ,Nat.pow_add]
      have v := Nat.mul_le_mul (moment q (w d)) z
      grind
    · rw [Nat.one_mul]
      exact z

theorem total_value (t : Twice L) (q : Nat) (w : Nat → Nat) (r : Point d) (b : Box d) :
    Tropicbird.weighted L (value q w r b) = 2 * norm q w r b :=
  Tropicbird.count t _ _

end Ternary.Warbler
