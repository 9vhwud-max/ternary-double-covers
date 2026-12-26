import Ternary.VeeryPeak

/-! Two integer tangents and an exponent comparison. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Bernoulli's inequality in both directions needed for a tangent. -/
theorem rising (a n : Nat) : (a+n) * a^n ≤ a * (a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    have t := Nat.mul_le_mul_right (a+1) ih
    have y : 0 ≤ n * a^n := Nat.zero_le _
    grind

theorem falling (a n : Nat) :
    (a+1)*(a+1)^n ≤ (a+1)*a^n + n*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    have t := Nat.mul_le_mul_right a ih
    have y : 0 ≤ n * (a+1)^n := Nat.zero_le _
    grind

/-- A supporting line for the geometric sequence at an integer index. -/
theorem tangent (q x n : Nat) :
    (q+1+x)*(q+1)^n*q^x ≤ (q+1)*(q+1)^x*q^n + n*(q+1)^n*q^x := by
  rcases Nat.le_total n x with e|e
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.pow_add,Nat.pow_add]
    have h := Nat.mul_le_mul_left ((q+1)^n*q^n) (rising q z)
    have g := Nat.mul_le_mul_left ((q+1)^n*q^n) (Nat.pow_le_pow_left (Nat.le_succ q) z)
    grind
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.pow_add,Nat.pow_add]
    have h := Nat.mul_le_mul_left ((q+1)^x*q^x) (falling q z)
    grind

def middle (q : Nat) := q*(q+1)
def denom (q : Nat) := 2*middle q
def pairSum (q n : Nat) := q^(2*n) + (q+1)^(2*n)
def top (q : Nat) := pairSum q 1

theorem top_step (q : Nat) : top q = denom q + 1 := by
  unfold top pairSum denom middle
  grind

theorem ratio (q : Nat) (p : 0 < q) :
    top q ^ (2*q) * q ≤ denom q ^ (2*q) * (q+1) := by
  have e := falling (denom q) (2*q)
  have g := Nat.pow_le_pow_left (Nat.le_succ (denom q)) (2*q)
  rw [top_step]
  generalize (denom q+1)^(2*q) = a at *
  generalize denom q ^ (2*q) = b at *
  unfold denom middle at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q from by omega)
  grind

end Ternary.Warbler
