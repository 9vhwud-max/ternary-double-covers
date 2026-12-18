import Ternary.Tower
import Ternary.FlagBound

/-! A finite separation even after rounding the conclusion of a price proof. -/
namespace Ternary.Chart.Relax

private theorem exponential {d : Nat} (hd : 13 ≤ d) :
    8*(d+14)*(d+1) ≤ 2^d := by
  induction hd with
  | refl => decide
  | @step n hn ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left n hn
    grind

/-- Every integer lower bound obtainable by the price system is strictly
weaker than the edge-flag estimate from dimension 624 on. -/
theorem flag_separation {d b U B : Nat} (hd : 624 ≤ d)
    (p : Price d (fun _ => U) B) (strict : (b-1)*U < B)
    {L : List (Box d)} (h : Double L) : b < L.length := by
  have low := Nat.mul_le_mul_left (d+1) (flag_bound h)
  have high := Nat.mul_lt_mul_of_pos_left (tower_ceiling p strict)
    (show 0 < 8*(d+14) by omega)
  have gap := Nat.mul_le_mul_right (2^d)
    (show 144*(d+14)+1 ≤ 147*(d+1) by omega)
  have extra := exponential (d := d) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 8*(d+14)*(d+1))
  have := Nat.mul_le_mul_left (8*(d+14)*(d+1)) (show b ≤ b-1+1 by omega)
  grind

end Ternary.Chart.Relax
