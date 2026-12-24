import Ternary.TiliaBound

/-! A universal support comparison through six axes or twelve boxes. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def allowance (d m : Nat) : Nat :=
  if d ≤ 2 ∨ m ≤ 5 then 0 else if d ≤ 3 ∨ m ≤ 8 then 1 else 2

theorem monotone {d e m n : Nat} (h : d ≤ e) (k : m ≤ n) :
    allowance d m ≤ allowance e n := by
  unfold allowance;(repeat' split) <;> omega

theorem subcost {j k m n : Nat} (l : 2 ≤ m) (r : 2 ≤ n)
    (p : j+k ≤ 6 ∨ m+n-2 ≤ 12) :
    allowance j m + allowance k n ≤ allowance (j+k) (m+n-2) := by
  by_cases a : j ≤ 2 ∨ m ≤ 5
  · rw [show allowance j m = 0 by simp [allowance,a],Nat.zero_add]
    exact monotone (by omega) (by omega)
  by_cases b : k ≤ 2 ∨ n ≤ 5
  · rw [show allowance k n = 0 by simp [allowance,b],Nat.add_zero]
    exact monotone (by omega) (by omega)
  have j1 : allowance j m = 1 := by unfold allowance;(repeat' split) <;> omega
  have k1 : allowance k n = 1 := by unfold allowance;(repeat' split) <;> omega
  rw [j1,k1];unfold allowance;(repeat' split) <;> omega

theorem Atlas.budget {d m t : Nat} (r : Atlas d m t) (small : d ≤ 6 ∨ m ≤ 12) :
    2*t + 2*2^d ≤ (m + allowance d m)*2^d := by
  induction r with
  | point | triangle | affine => decide
  | @normal d t n e =>
    rcases (show d=3 ∨ d=4 ∨ d=5 ∨ d=6 by omega) with w|w|w|w <;>
      subst d <;> simp [allowance] at e ⊢ <;> omega
  | @idle d m t _ ih =>
    have u := ih (by omega)
    have v := Nat.mul_le_mul_right (2^d)
      (Nat.add_le_add_left (monotone (Nat.le_succ d) (Nat.le_refl m)) m)
    rw [Nat.pow_succ];grind
  | @join j k m n t u _ _ a b ih ig =>
    have l := a.min;have r := b.min
    exact combine (subcost l r small) (by omega) (ih (by omega)) (ig (by omega))

theorem compare (h : Valid I L) (nd : I.Nodup) (s : I.length ≤ 6 ∨ L.length ≤ 12) :
    supportLines I L ≤ supportSize I L := by
  rw [supportLines_eq h nd]
  have z := twice_supportSize h nd
  by_cases e : 0 < L.length
  · have r := (spectrum h nd e).budget s
    have f := Nat.mul_le_mul_right (2^I.length)
      (show allowance I.length L.length ≤ 2 by unfold allowance;(repeat' split) <;> omega)
    rw [Nat.add_mul,Nat.mul_comm L.length] at r
    omega
  · have nil : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    have eq : full I [] = total I (fun _ => 0) :=
      total_eq fun _ _ => single_nil _
    rw [eq,total_const,Nat.zero_mul];exact Nat.zero_le _

end Ternary.Tilia
