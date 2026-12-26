import Ternary.WarblerScale

/-! The first-boundary square sum is bounded independently of the width. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

set_option exponentiation.threshold 1024

theorem check_base {a : Nat} (e : a = 64) :
    4^5 * a^(a*7) < (a+1)^(a*7) := by
  cases e
  decide

theorem compare_base {n z : Nat} (v : 0 < n)
    (e : 65^(64*z) ≤ 4^n * 64^(64*z)) : 5*z < 7*n := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le bad
  have a := Nat.pow_le_pow_left e 5
  have b := Nat.pow_lt_pow_left (check_base rfl) (Nat.ne_of_gt v)
  change (4^5 * 64^(64*7))^n < (65^(64*7))^n at b
  have fix : 64*z*5 = 64*7*n + 64*d := by
    rw [show 64*z*5 = 64*(5*z) by grind,h]
    grind
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul (4:Nat),← Nat.pow_mul,fix,
    Nat.pow_add,Nat.pow_add,Nat.mul_comm n 5,Nat.pow_mul 4] at a
  rw [Nat.mul_pow,← Nat.pow_mul (64:Nat),← Nat.pow_mul (65:Nat)] at b
  have u := Nat.mul_lt_mul_of_pos_right b (show 0 < 64^(64*d) from Nat.pow_pos (by decide))
  have w := Nat.mul_le_mul_left (65^(64*7*n))
    (Nat.pow_le_pow_left (show 64 ≤ 65 by decide) (64*d))
  grind

/-- The sum of squared deficits on one actual row is O(m²), not O(k m²). -/
theorem square_bound (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (u : units a = 1) :
    let m := 2^(bridges r a.1)
    5*sqLoss (axes r a.1) m (flow L r a.1) < 7*(m*m) := by
  have pm : 0 < 2^(bridges r a.1) := Nat.pow_pos (by decide)
  exact compare_base (Nat.mul_pos pm pm) (exponential t ha h u (s:=64) (by decide))

theorem ordinary_squares {B : List (Box d)} (t : Double B) (hb : b ∈ B)
    (h : matchesAt r b = 0) :
    let m := 2^(bridges r b)
    5*sqLoss (axes r b) m (flow (tag B []) r b) < 7*(m*m) :=
  square_bound (ordinary B t) (a:=(b,false)) (by simp [tag,hb]) h rfl

end Ternary.Warbler
