import Ternary.EmberPatternMain

namespace Ternary.EmberPattern
open Lower Chart DawnMix
set_option maxHeartbeats 1500000
variable {d : Nat} {A S M : List (Box (d+3))}

private theorem tiny (f : I → Nat) (h : tri f = 0) (i : I) : f i = 0 := by
  unfold tri at h
  rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> omega

private theorem planePrice {α : Type} {L : List α} {u v w : α → Side} {m : α → Nat} {R : Array3}
    (h : wide L u) (q : wide L w) (a : ∀ i j k, (arr L u v w m i j k+R i j k)%4=2)
    (j : I) : 1 ≤ plane (fun i j k => fuel (R i j k)) j := by
  apply Classical.byContradiction;intro no
  have f : plane (fun i j k => fuel (R i j k)) j = 0 := by omega
  have g (i k) : arr L u v w m i j k % 4 = 2 := by
    have t := tiny _ (tiny _ f k) i
    change fuel (R i j k) = 0 at t
    have := a i j k
    unfold fuel at t;split at t <;> omega
  have c (k) : tri (fun i => arr L u v w m i j k) % 4 = 2 := by
    have := g 0 k;have := g 1 k;have := g 2 k
    simp only [tri];omega
  have := evenPlane L u v w m h q j
  have := c 0;have := c 1;have := c 2
  simp only [plane,tri] at *
  omega

theorem feeThree (h : Mixed (A++S) M) (p : Pairs A) (x : Window d) :
    3 ≤ residualFee S M x := by
  have z : ∀ i j k : I,
      (tr A x i j k + (tr S x i j k + 2*tr M x i j k)) % 4 = 2 := by
    intro i j k
    have e (t : Point d) : tally A (i,j,k,t) + (tally S (i,j,k,t) + 2*tally M (i,j,k,t)) = 2 := by
      rw [←Nat.add_assoc,←Cycle.count_join A S (i,j,k,t)];exact h _
    rw [projectedTrace,projectedTrace,projectedTrace,←mass_mul,←mass_add,←mass_add,
      funext e,mass_two]
  have r := planePrice (L:=A) (m:=tailVol x) (u:=first) (v:=second) (w:=third)
    (R:=fun i j k => tr S x i j k + 2*tr M x i j k)
    (fun b m => (p b m).1) (fun b m => (p b m).2.2) z
  unfold residualFee
  rw [←planes,tri]
  have := r 0;have := r 1;have := r 2;omega

theorem residualPrice (h : Mixed (A++S) M) (p : Pairs A) :
    6*2^d ≤ 2*(DawnMix.cost S + DawnMix.cost M) + debt S := by
  have y : 3*4^d ≤ fee S M := by
    have a := census_mono 1 1 (feeThree h p)
    rw [census_const] at a
    exact a
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at y
  have t := Nat.mul_le_mul_left 2 y
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans t (allowance S M))

end Ternary.EmberPattern
