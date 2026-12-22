import Ternary.IrisGapParity

/-! Uniform upper tail for windows with more than five sixths stars. -/
namespace Ternary.IrisGap
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+3))}

def rare (d s : Nat) := if 5*d < 6*s then 1 else 0
def tailCount (d : Nat) := census 1 1 (fun x : Window d => rare d (stars x))

private theorem weightSum (d : Nat) :
    census 1 1 (fun x : Window d => 16^(stars x)) = 19^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [census,Nat.pow_succ]
    simp only [stars,ite_true,reduceCtorEq,ite_false,Nat.one_mul,Nat.pow_succ,
      Nat.mul_comm _ 16,census_add,census_mul,ih]
    grind

set_option exponentiation.threshold 512 in
private theorem exponential (d : Nat) (big : 300 ≤ d) :
    40*19^d ≤ 2^(10*d/3)*2^d := by
  have e : 80^3*(19^3)^d ≤ (2^13)^d := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le big
    rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel)
      (Nat.pow_le_pow_left (show (19:Nat)^3 ≤ 2^13 by decide) _)
  rw [←Nat.pow_mul,←Nat.pow_mul] at e
  apply Nat.le_of_not_gt
  intro h
  have v := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt h)) 3
  rw [←Nat.pow_add,show 2*2^(10*d/3+d)=(2:Nat)^(10*d/3+d+1) by
      rw [Nat.pow_succ,Nat.mul_comm],←Nat.pow_mul,←Nat.mul_assoc,
      Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm d 3] at v
  have k := Nat.pow_lt_pow_right (show 1<(2:Nat) by decide)
    (show 13*d<(10*d/3+d+1)*3 by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans v e) k

theorem rareBound (d : Nat) (big : 300 ≤ d) : 40*tailCount d ≤ 2^d := by
  have l (s : Nat) : 2^(10*d/3)*rare d s ≤ 16^s := by
    unfold rare
    split
    · rw [Nat.mul_one,show (16:Nat)=2^4 by rfl,←Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp
  have e := census_mono 1 1 (fun x : Window d => l (stars x))
  rw [census_mul,weightSum] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (10*d/3))
  unfold tailCount
  rw [Nat.mul_left_comm _ 40]
  exact Nat.le_trans (Nat.mul_le_mul_left 40 e) (exponential d big)

end Ternary.IrisGap
