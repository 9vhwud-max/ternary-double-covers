import Ternary.HaloPeak

/-! A family of exact exponential rates valid at every rational scale. -/
namespace Ternary.HaloTilt
set_option maxHeartbeats 3500000

/-- Bernoulli's inequality with no division and no real powers. -/
theorem bernoulli (n A B C D : Nat) (le : C ≤ A) (p : B*A ≤ B*C+D*A) :
    B*A^n ≤ B*C^n + n*D*A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t := Nat.mul_le_mul_right (A^n) p
    have s := Nat.mul_le_mul_right C ih
    have k := Nat.mul_le_mul_left (n*D*A^n) le
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

private theorem loss (A h X Y : Nat) (x : X=A+h) (y : Y+3*h=A) :
    X^3*Y ≤ A^4 ∧ (A*A)*A^4 ≤ (A*A)*(X^3*Y)+(17*h*h)*A^4 := by
  subst X
  rw [←y]
  constructor <;> grind

private theorem compare (k A h X : Nat) (x : X=A+h)
    (lo : 128*k*h ≤ A) (hi : A ≤ 132*k*h) (w : h ≤ A) :
    (256*k+1)*A*(A*A)+256*k*X*(k*(17*h*h)) ≤ 256*k*X*(A*A) := by
  have t := Nat.mul_le_mul_right (A*A) hi
  have r := Nat.mul_le_mul_left (68*k*h*A) lo
  have s := Nat.mul_le_mul_left (256*k*k*(17*h*h)) (show X ≤ 2*A by omega)
  subst X
  grind

def base (k : Nat) := 3*(64*k+1)*(64*k+1)+(64*k)*(64*k)

theorem blockRate (k : Nat) (pos : 0 < k) :
    (256*k+1)*(base k)^(4*k+1) ≤
      (256*k)*(4^(4*k+1)*(weight (64*k+1) (64*k) (4*k+1) k)^2) := by
  let A := base k
  let h := 128*k+1
  let X := 4*(64*k+1)^2
  let Y := 4*(64*k)^2
  have x : X=A+h := by unfold X A base h;grind
  have y : Y+3*h=A := by unfold Y A base h;grind
  have lo : 128*k*h ≤ A := by unfold A base h;grind
  have hi : A ≤ 132*k*h := by
    have z := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
    unfold A base h;grind
  have l := loss _ _ _ _ x y
  have t := bernoulli k _ _ _ _ l.1 l.2
  have u := compare k A h X x lo hi (by omega)
  have w : (256*k+1)*A*(A^4)^k ≤ (256*k)*X*(X^3*Y)^k := by
    have p : 0 < A := by unfold A base;grind
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p p)
    have t1 := Nat.mul_le_mul_right (256*k*X) t
    have u1 := Nat.mul_le_mul_right ((A^4)^k) u
    grind
  change (256*k+1)*A^(4*k+1) ≤ _
  rw [Nat.pow_succ,Nat.pow_mul A]
  rw [Nat.mul_pow,←Nat.pow_mul X] at w
  have e : 4^(4*k+1)*(weight (64*k+1) (64*k) (4*k+1) k)^2 =
      X^(3*k+1)*Y^k := by
    unfold X Y weight
    rw [show 4*k+1-k=3*k+1 by omega,Nat.mul_pow _ _ 2,
      show 4*k+1=3*k+1+k by omega,Nat.pow_add 4,
      Nat.mul_pow 4,Nat.mul_pow 4,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      Nat.mul_comm 2 (3*k+1),Nat.mul_comm 2 k]
    ac_rfl
  rw [e,Nat.pow_succ X]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans w (Nat.le_of_eq (by ac_rfl)))

theorem tailRate (k r : Nat) (le : r ≤ 4*k) :
    (base k)^r ≤ 2*(4^r*(weight (64*k+1) (64*k) r r)^2) := by
  let A := base k
  let h := 128*k+1
  let Y := 4*(64*k)^2
  have y : Y+3*h=A := by unfold Y A base h;grind
  have p : 0 < A := by unfold A base;grind
  have f : 2*r*(3*h) ≤ A := by
    have := Nat.mul_le_mul_right (6*h) le
    have t : 24*k*h ≤ A := by unfold A base h;grind
    grind
  have eq : 4^r*(weight (64*k+1) (64*k) r r)^2 = Y^r := by
    unfold weight Y
    rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,Nat.mul_pow 4,
      ←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm r 2]
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ p
  have b := bernoulli r A A Y (3*h) (by omega) (by rw [←y];grind)
  have z := Nat.mul_le_mul_right (A^r) f
  change A*A^r ≤ A*(2*Y^r)
  grind

end Ternary.HaloTilt
