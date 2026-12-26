import Ternary.VeerySum

/-! Quadratic total of directional fees at an unpaid row. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- A failing row forces an aggregate ceiling even though any one
direction is allowed to be arbitrarily expensive. -/
theorem spread (x : ¬ Paid L r a) {H : Nat → Nat} (h : Covers L r a.1 H) :
    let k := bridges r a.1
    let m := 2^k
    let F := total (axes r a.1) H
    if units a = 1 then k*k*m + 8*F < 4*m*F else k*k*m + F < m*F := by
  have v := aggregate_fee h
  unfold Paid Enough at x
  dsimp only
  have kn : bridges r a.1 ≠ 0 := by
    intro g
    rw [g,Nat.pow_zero] at x
    split at x <;> omega
  generalize bridges r a.1 = k at *
  generalize 2^k = m at *
  have p : 0 < 2^d := Nat.pow_pos (by decide)
  generalize market L r a.1 = W at *
  generalize total (axes r a.1) H = F at *
  generalize 2^d = T at *
  have u : 0 < F := by
    by_cases f : F = 0
    · rw [f,Nat.zero_mul] at v
      have y : 0 < k*k*T := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) p
      omega
    · omega
  split at x
  · rename_i g
    rw [ite_eq_left g]
    have y := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge x) u
    have z := Nat.mul_le_mul_right m v
    apply Nat.lt_of_not_ge
    intro fail
    have y' := Nat.mul_le_mul_left T fail
    grind
  · rename_i g
    rw [ite_eq_right g]
    have y := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge x) u
    have z := Nat.mul_le_mul_right m v
    apply Nat.lt_of_not_ge
    intro fail
    have y' := Nat.mul_le_mul_left T fail
    grind

end Ternary.Veery
