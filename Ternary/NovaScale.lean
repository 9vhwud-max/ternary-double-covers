import Ternary.NovaSlopeStep
import Ternary.NovaAxis
import Ternary.NovaEntropy

/-! Geometric interpolation for unbounded list sizes and axis tests for double covers. -/
namespace Ternary.NovaSlope
open Lower Chart HaloAxis HaloLiftAxis DawnMix KiteCore KiteFace
set_option maxHeartbeats 3800000

def Bound (k D : Nat) : Prop :=
  ∀ {A : List (Box D)}, (∀ t, tally A t % 2=0) → 2^k*A.length ≤ 10*3^k →
    Price (2^D) (10*3^k) k (2^k*A.length) (2^k*NovaCover.weight A)

private theorem base (D : Nat) : Bound 0 D := by
  intro A h s
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at s ⊢
  have t := Nova.rate D h (by omega)
  have u := Nat.mul_le_mul_left (2^D) (start _ s)
  simp only [Nat.mul_add,Nat.mul_left_comm (2^D) 3,Nat.mul_left_comm (2^D) 2,
    Nat.mul_left_comm (2^D) 50] at u
  unfold Price
  rw [Nat.mul_left_comm (2^D) (4*0+25)]
  omega

private theorem pass {d k} (prev : Bound k d) (same : Bound (k+1) d)
    {B : List (Box d)} (p : ∀ t, tally B t % 2 = 0)
    (hi : 2*(2^k*B.length) ≤ 3*(10*3^k)) :
    Credit (2^d) (10*3^k) k (2^k*B.length) (2^k*NovaCover.weight B) := by
  apply transfer hi (prev p)
  have b := same p
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_comm (3^k),
    Nat.mul_left_comm 10 3,Nat.mul_assoc 2,Nat.mul_assoc 2] at b
  exact b hi

theorem geometric (k : Nat) (D : Nat) : Bound k D := by
  induction k generalizing D with
  | zero => exact base D
  | succ k prev =>
    induction D with
    | zero =>
      intro A h s
      have t := Nat.mul_le_mul_left (2^(k+1)) (NovaCover.checker h (fun i => Fin.elim0 i))
      have u := Nat.mul_le_mul_right (2^(k+1)*A.length) (show 16 ≤ 4*(k+1)+25 by omega)
      rw [Nat.mul_left_comm _ 2,Nat.pow_zero,Nat.one_mul] at t
      unfold Price save
      simp only [Nat.pow_zero,Nat.one_mul];omega
    | succ d ih =>
      intro A h s
      rw [Nat.pow_succ 2 k,Nat.pow_succ 3 k,Nat.mul_comm (2^k),Nat.mul_comm (3^k),
        Nat.mul_left_comm 10 3,Nat.mul_assoc 2] at s
      rw [Nat.pow_succ 2 d,Nat.pow_succ 2 k,Nat.pow_succ 3 k,Nat.mul_comm (2^k),
        Nat.mul_comm (3^k),Nat.mul_left_comm 10 3,Nat.mul_assoc 2,Nat.mul_assoc 2]
      by_cases l : 2^k*A.length ≤ 10*3^k
      · have p := prev (d+1) h l
        rw [Nat.pow_succ] at p
        have z : save (3*(10*3^k)) (2*(2^k*A.length)) = 8*(2^k*A.length) := by
          unfold save;omega
        have r : save (3*(10*3^k)) (2*(2^k*A.length)) ≤
            2*(save (10*3^k) (2^k*A.length)) + 8*(2^k*A.length) := by omega
        have t := Nat.mul_le_mul_left (2^d*2) r
        unfold Price at *
        rw [show 4*(k+1)+25=4+(4*k+25) by omega,Nat.add_mul,
          Nat.mul_add (2^d*2) (4*_)]
        simp only [Nat.mul_add,Nat.mul_left_comm (2^d*2) 2,Nat.mul_left_comm (2^d*2) 8,
          Nat.mul_left_comm (2^d*2) 4,Nat.mul_left_comm (4*k+25) 2] at t ⊢
        omega
      obtain ⟨v,u,a,r⟩ := minimum A 0
      refine scale _ k _ _ _ _ _ _ _ _ _ (fun j => NovaCover.weight (restrictList A 0 j))
        (by omega) s (NovaCover.lengths A 0) u a r (NovaCover.split A 0)
        (NovaCover.charge h 0 v) ?_ ?_
      · apply pass (prev d) ih (LimeFree.evenSingles h 0)
        exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) s
      intro j
      apply pass (prev d) ih (LimeProfile.fixed h 0 j)
      have := r j
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) s

end Ternary.NovaSlope
