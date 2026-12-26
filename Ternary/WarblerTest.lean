import Ternary.WarblerSupport

/-! Combining the first-order ledger with all higher layers. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem eliminate_energy {q l : Nat} (p : 0 < q)
    (h : denom q ^ (q*l) * (q+1)^l ≤ 2*top q ^ (q*l) * q^l) :
    (q+1)^l ≤ 4*q^l := by
  have t := Nat.pow_le_pow_left (ratio q p) l
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at t
  rw [Nat.mul_assoc 2 q l,Nat.two_mul,Nat.pow_add,Nat.pow_add] at t
  have z := Nat.mul_le_mul h h
  have g := Nat.mul_le_mul_left (4*q^l) t
  have d : 0 < denom q := Nat.mul_pos (by decide) (Nat.mul_pos p (Nat.succ_pos _))
  have u : 0 < denom q ^ (q*l) := Nat.pow_pos d
  have v : 0 < (q+1)^l := Nat.pow_pos (Nat.succ_pos q)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos u u) v)
  grind

theorem test (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (u : units a = 1) (w : Nat → Nat) {q l : Nat} (p : 0 < q)
    (x : 2^(bridges r a.1) * l + 2*payout L r a.1 w ≤
         2^(bridges r a.1) * total (axes r a.1) w)
    (y : energy (axes r a.1) w = q*l) :
    (q+1)^l ≤ 4*q^l := by
  have z := cancel_norm p (Nat.pow_pos (by decide)) (support t ha h u w p x)
    (norm_bound q w h)
  rw [y] at z
  exact eliminate_energy p z

end Ternary.Warbler
