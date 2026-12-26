import Ternary.WarblerLoss

/-! An integer exponential estimate at all bases. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Move all dependence on the corner volume into the exponent. -/
theorem rescale {s n z : Nat} (p : 0 < s) (v : 0 < n)
    (e : (s*n+1)^z ≤ 4*(s*n)^z) :
    (s+1)^z ≤ 4^n * s^z := by
  have y := rising (s*n) n
  have f : (s+1)*(s*n)^n ≤ s*(s*n+1)^n := by
    apply Nat.le_of_mul_le_mul_left _ v
    grind
  have a := Nat.pow_le_pow_left f z
  have b := Nat.pow_le_pow_left e n
  rw [Nat.mul_pow,Nat.mul_pow s ((s*n+1)^n),← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm n z,
    Nat.pow_mul,Nat.pow_mul] at a
  rw [Nat.mul_pow] at b
  have c := Nat.mul_le_mul_left (s^z) b
  have d : 0 < ((s*n)^z)^n := Nat.pow_pos (Nat.pow_pos (Nat.mul_pos p v))
  apply Nat.le_of_mul_le_mul_right _ d
  grind

/-- A dimension-independent exponential estimate for the squared
shortfalls. All integer bases are available in the same theorem. -/
theorem exponential (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (u : units a = 1) {s : Nat} (ps : 0 < s) :
    let m := 2^(bridges r a.1)
    let z := sqLoss (axes r a.1) m (flow L r a.1)
    (s+1)^(s*z) ≤ 4^(m*m) * s^(s*z) := by
  have pm : 0 < 2^(bridges r a.1) := Nat.pow_pos (by decide)
  exact rescale ps (Nat.mul_pos pm pm) (scaled_test t ha h u ps)

end Ternary.Warbler
