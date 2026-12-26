import Ternary.VeeryQuote

/-! The directional threshold per occurrence. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Prices needed by an ordinary row and by a mask row, respectively. -/
def Enough (p m T W : Nat) := if p = 1 then 4*T*m ≤ 8*T + W*m else T*m ≤ T + W*m

theorem balance_test {m T W : Nat} (u : 4 ≤ m)
    (h : 4*T*m ≤ 8*T + W*m) : 2*T ≤ W := by
  have j := Nat.mul_le_mul_left (2*T) u
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m)
  rw [Nat.mul_assoc 4] at h
  rw [Nat.mul_assoc 2 T m] at j ⊢
  omega

theorem ordinary_budget (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (v : Enough 1 (2^(bridges r a.1)) (2^d) (market L r a.1)) :
    2^d*2^(bridges r a.1) ≤ 2^d*2 + total L (share r a.1) := by
  by_cases k : 2 ≤ bridges r a.1
  · have z : 2^2 ≤ 2^(bridges r a.1) := Nat.pow_le_pow_right (by decide) k
    rw [Enough,ite_eq_left rfl] at v
    have y := balance_test z v
    have hw (i : Nat) (_ : i ∈ axes r a.1) :
        2 * quote L r a.1 i ≤ total (axes r a.1) (quote L r a.1) :=
      Nat.le_trans (Nat.mul_le_mul_left 2 (quote_cap _ _ _ _)) y
    have pair := floor_pair q ha h hw
    have bank := cash (quote_rates L r a.1)
    unfold market at v
    rw [Nat.mul_assoc 4] at v
    omega
  · have t : 2^(bridges r a.1) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) (Nat.le_add_right _ _)

theorem mask_budget (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (p : units a = 2) (v : Enough 2 (2^(bridges r a.1)) (2^d) (market L r a.1)) :
    2^d*2^(bridges r a.1) ≤ 2^d + total L (share r a.1) := by
  rw [Enough,ite_eq_right (by decide : ¬ (2:Nat) = 1)] at v
  exact Nat.le_trans v (Nat.add_le_add_left
    (Nat.le_trans (floor_mask q ha h p _) (cash (quote_rates L r a.1))) _)

def Paid (L : List (Item d)) (r : Point d) (a : Item d) :=
  Enough (units a) (2^(bridges r a.1)) (2^d) (market L r a.1)

def Works (L : List (Item d)) (r : Point d) :=
  ∀ a ∈ L, matchesAt r a.1 = 0 → Paid L r a

end Ternary.Veery
