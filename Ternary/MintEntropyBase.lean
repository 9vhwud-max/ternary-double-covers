import Init

/-! Dyadic piecewise-linear potential and the dispersion of the four child sizes. -/
namespace Ternary.MintEntropy
set_option maxHeartbeats 1800000

def cost : Nat → Nat → Nat
  | 0, n => 2*(n-1)
  | k+1, n => cost k n + (n-2^(k+1))

private theorem high (k n : Nat) (p : 2^k ≤ n) :
    cost k n + 2*2^k = (k+2)*n := by
  induction k with
  | zero => simp at p;simp [cost];omega
  | succ k ih =>
    rw [cost,Nat.pow_succ] at *
    have := ih (by omega)
    rw [show k+1+2=k+2+1 by omega,Nat.add_mul,Nat.one_mul]
    omega

theorem ceiling (k n : Nat) (p : n ≤ 2^k) : cost k n ≤ k*n := by
  induction k with
  | zero => simp at p;simp [cost];omega
  | succ k ih =>
    rw [cost,Nat.add_mul,Nat.one_mul]
    rw [Nat.pow_succ] at p
    by_cases v : n ≤ 2^k
    · have := ih v
      rw [Nat.pow_succ];omega
    have := high k n (by omega)
    rw [Nat.add_mul] at this
    rw [Nat.pow_succ];omega

private theorem part (k x n : Nat) (a : x ≤ n) (b : 2^k ≤ x) (c : n ≤ 2^(k+1)) :
    n*cost k x + x*n ≤ x*cost k n + x*x := by
  rw [Nat.pow_succ] at c
  have := congrArg (n * ·) (high k x b)
  have := congrArg (x * ·) (high k n (Nat.le_trans b a))
  have := Nat.mul_le_mul_left (n-x) c
  have := congrArg (n * ·) (Nat.sub_add_cancel a)
  have := congrArg ((2^k) * ·) (Nat.sub_add_cancel a)
  have := Nat.mul_le_mul_right (n-x) a
  have := congrArg (x * ·) (Nat.sub_add_cancel a)
  grind

private theorem chain (x m n X M N : Nat) (a : x ≤ m) (b : m ≤ n) (p : 0 < m)
    (h : m*X+x*m ≤ x*M+x*x) (u : n*M+m*n ≤ m*N+m*m) :
    n*X+x*n ≤ x*N+x*x := by
  have := Nat.mul_le_mul_left n h
  have := Nat.mul_le_mul_left x u
  have := Nat.mul_le_mul_left x (Nat.mul_le_mul_left (n-m) a)
  have := congrArg (x*x * ·) (Nat.sub_add_cancel b)
  have := congrArg (x*m * ·) (Nat.sub_add_cancel b)
  apply Nat.le_of_mul_le_mul_left _ p
  grind

theorem slope (k x n : Nat) (a : x ≤ n) (p : n ≤ 2^k) :
    n*cost k x + x*n ≤ x*cost k n + x*x := by
  induction k generalizing n with
  | zero =>
    simp at p
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
      rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> first | decide | omega
  | succ k ih =>
    rw [cost,cost,Nat.sub_eq_zero_of_le p,Nat.sub_eq_zero_of_le (Nat.le_trans a p),
      Nat.add_zero,Nat.add_zero]
    by_cases t : n ≤ 2^k
    · exact ih n a t
    by_cases v : 2^k ≤ x
    · exact part k x n a v p
    exact chain x (2^k) n _ _ _ (by omega) (by omega) (Nat.two_pow_pos _)
      (ih _ (by omega) (Nat.le_refl _)) (part k _ _ (by omega) (Nat.le_refl _) p)

end Ternary.MintEntropy
