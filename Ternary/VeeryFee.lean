import Ternary.VeeryMarket

/-! Maximum directional fees and reciprocal rates. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- A ceiling schedule only needs to dominate donors with actual contact. -/
def Covers (L : List (Item d)) (r : Point d) (b : Box d) (H : Nat → Nat) :=
  (∀ i, 1 ≤ H i) ∧ ∀ e ∈ L, edge r b e.1 ≠ 0 → firstFee r e ≤ H (slot r e.1)

variable {H : Nat → Nat}

theorem combined (r : Point d) (c : Box d) :
    matchesAt r c + bridges r c ≤ d := by
  unfold matchesAt
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    have v := ih r.2 c.2
    rw [bridges,Root.agreement]
    split <;> split <;> first | omega | grind

theorem exact_fee (r : Point d) (b : Box d) (e : Item d)
    (x : edge r b e.1 ≠ 0) :
    firstFee r e * limit r b e (slot r e.1) = 2^d := by
  have u : matchesAt r e.1 = 1 := by
    unfold edge at x
    split at x
    · assumption
    · contradiction
  have y := combined r e.1
  have k := bridges_le r e.1
  let n := d - bridges r e.1
  have v : units e * (2^n / units e) = 2^n := by
    rcases units_range e with z|z
    · simp [z]
    · have w : 1 ≤ n := by unfold n; omega
      have g : 2^1 ∣ 2^n := Nat.pow_dvd_pow 2 w
      rw [z,Nat.mul_div_cancel' g]
  rw [firstFee,ite_eq_left u,limit,ite_eq_left ⟨x,rfl⟩,Nat.mul_comm (units e),
    Nat.mul_assoc,v,← Nat.pow_add,Nat.add_sub_of_le k]

theorem reciprocal (h : Covers L r b H) (i : Nat) :
    2^d ≤ H i * quote L r b i := by
  have m : 2^d ≤ H i * 2^d := by simpa using Nat.mul_le_mul_right (2^d) (h.1 i)
  induction L with
  | nil => exact m
  | cons a L ih =>
    change 2^d ≤ H i * min (limit r b a i) (quote L r b i)
    rcases Nat.le_total (limit r b a i) (quote L r b i) with e|e
    · rw [Nat.min_eq_left e]
      by_cases u : edge r b a.1 ≠ 0 ∧ slot r a.1 = i
      · rw [← u.2]
        exact Nat.le_trans (Nat.le_of_eq (exact_fee r b a u.1).symm)
          (Nat.mul_le_mul_right _ (h.2 _ List.mem_cons_self u.1))
      · rw [limit,ite_eq_right u]; exact m
    · rw [Nat.min_eq_right e]
      exact ih ⟨h.1,fun c hc => h.2 _ (List.mem_cons_of_mem _ hc)⟩

end Ternary.Veery
