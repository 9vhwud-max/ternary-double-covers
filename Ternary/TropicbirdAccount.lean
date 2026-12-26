import Ternary.TropicbirdRow

/-! Quantitative reimbursement from the first boundary. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- The cost comparison will also be used after rescaling individual donors. -/
def Account (k p g : Nat) : Prop :=
  ∀ t : Nat, 4*t*k*2^k + 2*t*(t+1)*p*2^k + k*2^k ≤
    k*k*2^k + 4*t*(t+1)*2^k + 4*t*g

variable {k p g : Nat}

theorem Account.quarter (f : Account k p g) (u : 2 ≤ k) :
    2*p*k*2^k ≤ k*2^k + 4*g := by
  cases k with
  | zero => contradiction
  | succ n =>
    have e := f n
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    generalize 2^(n+1) = m at *
    grind

theorem Account.plain (f : Account k p g) (u : p = 1 ∨ p = 2) (v : 2 ≤ k) :
    k*2^k ≤ 4*g := by
  have z := f.quarter v
  rcases u with rfl|rfl <;> rw [Nat.mul_assoc (2*_)] at z <;> omega

theorem Account.wide (f : Account k p g) (u : p = 1 ∨ p = 2) (v : 4 ≤ k) :
    p*2^k ≤ g := by
  have z := f.quarter (by omega)
  have y := Nat.mul_le_mul_right (2^k) v
  rw [Nat.mul_assoc (2*p)] at z
  rcases u with rfl|rfl <;> omega

def saving (k p : Nat) : Nat := if k = 0 ∧ p = 1 then 1 else if 4 ≤ k then 2 else 0

theorem Account.pay (f : Account k p g) (u : p = 1 ∨ p = 2) :
    p*2^k + saving k p ≤ 2 + g := by
  by_cases v : 4 ≤ k
  · have h := f.wide u v
    simp [saving,v,show k ≠ 0 by omega]
    omega
  have h := f 1
  have j := f 2
  have c : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases c with rfl|rfl|rfl|rfl <;> rcases u with rfl|rfl <;>
    simp [saving] at h j ⊢ <;> omega

theorem Account.scaled (f : Account k p g) (u : p = 1 ∨ p = 2) {n : Nat}
    (m : n = 1 ∨ 4*n ≤ k) (nz : 1 ≤ n) :
    n*(p*2^k + saving k p) ≤ 2*n+p*g := by
  rcases m with rfl|le
  · have e := f.pay u
    rcases u with rfl|rfl <;> omega
  · have v : 4 ≤ k := by omega
    have t := Nat.le_trans (Nat.mul_le_mul_right (2^k) le) (f.plain u (by omega))
    rw [Nat.mul_assoc] at t
    have y := Nat.mul_le_mul_left p (show n*2^k ≤ g by omega)
    simp only [saving,ite_eq_right (show ¬(k=0 ∧ p=1) by omega),ite_eq_left v,
      Nat.mul_add]
    rw [Nat.mul_left_comm n p,Nat.mul_comm n 2,Nat.add_comm]
    exact Nat.add_le_add_left y _

theorem account (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0) :
    Account (bridges r a.1) (units a) (grant L r a.1) :=
  fun t => row q ha h t

end Ternary.Tropicbird
