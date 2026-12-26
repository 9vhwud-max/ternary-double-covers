import Ternary.WarblerTangent

/-! A quadratic bound for the product of symmetrized powers. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- A two-term calculation for the ratio of consecutive moments.
The gap is (a-b)^2 (a x - b y)^2. -/
theorem square_pair (a b x y : Nat) (e : a ≤ b) (f : x ≤ y) :
    (x*a*a+y*b*b)*(x+y)*(4*a*b) ≤ (x*a+y*b)*(x*a+y*b)*((a+b)*(a+b)) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le f
  have h : 0 ≤ z*z*(x*z+s*a+s*z)*(x*z+s*a+s*z) := Nat.zero_le _
  grind

theorem moment_step (q n : Nat) :
    pairSum q (n+2) * pairSum q n * (denom q * denom q) ≤
    pairSum q (n+1) * pairSum q (n+1) * (top q * top q) := by
  have h := square_pair (q^2) ((q+1)^2) (q^(2*n)) ((q+1)^(2*n))
    (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  unfold top pairSum denom middle
  rw [show 2*(n+2) = 2*n+2+2 by omega,show 2*(n+1)=2*n+2 by omega]
  simp only [Nat.pow_add]
  grind

theorem moment_pos (q n : Nat) : 0 < pairSum q n := by
  have h : 0 < (q+1)^(2*n) := Nat.pow_pos (by omega)
  unfold pairSum
  omega

theorem ratio_chain (q n : Nat) :
    2*pairSum q (n+1)*denom q^(2*n) ≤ pairSum q n * top q * top q^(2*n) := by
  induction n with
  | zero => simp [top,pairSum]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,Nat.pow_add,Nat.pow_add]
    have z := Nat.mul_le_mul_left (2*denom q^(2*n)) (moment_step q n)
    have s := Nat.mul_le_mul_right (pairSum q (n+1) * (top q * top q)) ih
    apply Nat.le_of_mul_le_mul_left _ (moment_pos q n)
    grind

theorem moment (q n : Nat) :
    pairSum q n * denom q ^ (n*n) ≤ 2 * middle q ^ n * top q ^ (n*n) := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [show (n+1)*(n+1) = n*n+2*n+1 by grind,Nat.pow_succ,Nat.pow_succ,
      Nat.pow_succ,Nat.pow_add,Nat.pow_add]
    have e := Nat.mul_le_mul_right (denom q^(n*n)*middle q) (ratio_chain q n)
    have g := Nat.mul_le_mul_right (top q * top q^(2*n)*middle q) ih
    rw [show denom q = 2*middle q from rfl] at e g ⊢
    grind

end Ternary.Warbler
