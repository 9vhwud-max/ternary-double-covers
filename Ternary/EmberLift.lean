import Ternary.EmberLiftSeed

/-! One ordinary dimension suffices to test a complete mixed floor. -/
namespace Ternary.EmberLift
open DawnMix
set_option maxHeartbeats 2000000
variable {d : Nat} {S M : List (Box d)}

theorem hybrid {k t h : Nat} (p : Mixed S M) (loss : S.length + M.length + h ≤ 2^d)
    (pos : 0 < h) (lo : 2 ≤ k) (u : M.length < t*h*(2*k-3)) :
    ∃ y, Realized (2^k + d*t) y ∧ y < 2^(2^k + d*t) := by
  obtain ⟨C,f,v⟩ := CometBuild.upper (d:=2^k) lo (Nat.le_refl _)
  have r : Realized (2^k) C.length := ⟨_,f,rfl⟩
  have a : Loss 1 1 h S M := by simpa [Loss] using loss
  have e : M.length*(1*C.length) < M.length*(1*2^(2^k)) + t*h*2^(2^k) := by
    have a := Nat.mul_le_mul_left M.length v
    have b := Nat.mul_lt_mul_of_pos_right u (Nat.two_pow_pos (2^k))
    rw [show 2*k-2=(2*k-3)+1 by omega] at a
    apply Nat.lt_of_mul_lt_mul_left (a:=2*k-3)
    grind
  simpa using below (t:=t) p a pos r e

private theorem slack (n : Nat) : (n+11)*(2*n+15) ≤ 2^(n+9) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+9=n+9+1 by omega,Nat.pow_succ];grind

private theorem room (n : Nat) :
    4*2^(n+9) ≤ (3*2^(n+9)/(n+11))*(2*n+15) := by
  let w := 2^(n+9)
  let t := 3*w/(n+11)
  have a : 3*w ≤ t*(n+11)+(n+11) := by
    have := Nat.mod_add_div (3*w) (n+11)
    have := Nat.mod_lt (3*w) (show 0<n+11 by omega)
    unfold t
    rw [Nat.mul_comm (3*w/(n+11))]
    omega
  have b := Nat.mul_le_mul_right (2*n+15) a
  have c : (n+11)*(2*n+15) ≤ w := slack n
  change 4*w ≤ t*(2*n+15)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+11 by omega)
  grind

theorem high (z : through (2^d)) (large : 11 ≤ d) : Floor d := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le large
  rw [Nat.add_comm] at e
  subst d
  intro S M p
  apply Classical.byContradiction
  intro no
  let t := 3*2^(n+9)/(n+11)
  have hp : 2^(n+11) = 4*2^(n+9) := by
    rw [show n+11 = 2+(n+9) by omega,Nat.pow_add]
  have good : M.length < t*1*(2*(n+9)-3) := by
    rw [Nat.mul_one,show 2*(n+9)-3=2*n+15 by omega]
    apply Nat.lt_of_lt_of_le _ (room n)
    omega
  obtain ⟨y,f,lt⟩ := hybrid p (by omega) (by decide : 0<1) (by omega) good
  have q : (n+11)*t ≤ 3*2^(n+9) := Nat.mul_div_le _ _
  exact Nat.not_lt_of_ge (z _ (by omega) y f) lt

/-- For every d it suffices to test the ordinary bound in just one
dimension, 2^d, to obtain the mixed bound in dimension d. -/
theorem horizon (h : Ordinary (2^d)) : Floor d := by
  rcases Nat.lt_or_ge d 11 with a|a
  · exact low (downward h) (by omega)
  · exact high (downward h) a

theorem convert (h : Mixed S M) (e : S.length + M.length < 2^d) :
    ∃ L : List (Box (2^d)), Double L ∧ L.length < 2^(2^d) := by
  apply Classical.byContradiction;intro no
  apply Nat.not_lt_of_ge (horizon _ S M h) e
  intro L z
  exact Nat.le_of_not_lt fun t => no ⟨L,z,t⟩

end Ternary.EmberLift
