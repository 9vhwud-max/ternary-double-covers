import Ternary.JointCounts
import Ternary.StepNine

/-!
# A congruence cut on every eight-dimensional slice
The last two window layers only see box ranks zero, one and two.
Reducing the volume identity modulo eight on the *same slice*
gives a stronger integral inequality and its equality cases.
-/
namespace Ternary.Joint
open Lower Chart

theorem volume_low {d : Nat} {L : List (Box d)} (h : Double L) :
    ∃ m, C L 0 + 2*C L 1 + 4*C L 2 + 8*m = 2*3^d := by
  let tail := fun x : Box d => if 3 ≤ pairs x then 2^(pairs x-3) else 0
  have e (x : Box d) : 2^pairs x =
      (if pairs x = 0 then 1 else 0) +
      2*(if pairs x = 1 then 1 else 0) +
      4*(if pairs x = 2 then 1 else 0) + 8*tail x := by
    unfold tail
    by_cases hx : 3 ≤ pairs x
    · simp only [hx, show pairs x ≠ 0 by omega, show pairs x ≠ 1 by omega,
        show pairs x ≠ 2 by omega, ite_true, ite_false, Nat.mul_zero, Nat.zero_add]
      rw [show (8 : Nat) = 2^3 by rfl, ← Nat.pow_add, Nat.add_sub_of_le hx]
    · have : pairs x = 0 ∨ pairs x = 1 ∨ pairs x = 2 := by omega
      rcases this with h|h|h <;> rw [h] <;> decide
  refine ⟨total L tail, ?_⟩
  have hv := volume h
  simp only [e, total_plus, total_scale] at hv
  exact hv

private theorem low_layer {L : List (Box 8)} (h : Double L)
    (t a b c : Nat) (hh : ∀ k : Fin 9,
      Step.budget 8 (fun s => if s=t then 1 else 0) k.val =
        a*(if k.val=0 then 1 else 0) + b*(if k.val=1 then 1 else 0) +
        c*(if k.val=2 then 1 else 0)) :
    allWeight 8 (fun s => 50400 * (if s=t then 1 else 0)) 0 ≤
      a*C L 0 + b*C L 1 + c*C L 2 := by
  have e (x : Box 8) : Step.budget 8 (fun s => if s=t then 1 else 0) (pairs x) =
      a*(if pairs x=0 then 1 else 0) + b*(if pairs x=1 then 1 else 0) +
      c*(if pairs x=2 then 1 else 0) := hh ⟨pairs x, Nat.lt_succ_of_le (pairs_le x)⟩
  have hl := Step.layer (fun s => if s=t then 1 else 0) h
  unfold Step.budget at e
  simp only [e,total_plus,total_scale] at hl
  exact hl

theorem eight_top {L : List (Box 8)} (h : Double L) :
    6 ≤ 3*C L 0 + 2*C L 1 := by
  have hu := low_layer h 8 25200 16800 0 (by decide +kernel)
  have hv : allWeight 8 (fun s => 50400 * (if s=8 then 1 else 0)) 0 = 50400 := by
    decide +kernel
  rw [hv] at hu
  omega

theorem eight_next {L : List (Box 8)} (h : Double L) :
    144 ≤ 24*C L 0 + 20*C L 1 + 6*C L 2 := by
  have hu := low_layer h 7 201600 168000 50400 (by decide +kernel)
  have hv : allWeight 8 (fun s => 50400 * (if s=7 then 1 else 0)) 0 = 1209600 := by
    decide +kernel
  rw [hv] at hu
  omega

theorem eight_tight {L : List (Box 8)} (h : Double L)
    (he : 19*C L 0 + 14*C L 1 + 4*C L 2 ≤ 102) :
    (C L 0 = 0 ∧ C L 1 = 3 ∧ C L 2 = 15) ∨
    (C L 0 = 0 ∧ C L 1 = 5 ∧ C L 2 = 8) ∨
    (C L 0 = 0 ∧ C L 1 = 7 ∧ C L 2 = 1) ∨
    (C L 0 = 2 ∧ C L 1 = 0 ∧ C L 2 = 16) := by
  obtain ⟨m,hm⟩ := volume_low h
  have hu := eight_top h
  have hv := eight_next h
  have : C L 0 = 0 ∨ C L 0 = 2 ∨ 4 ≤ C L 0 := by omega
  rcases this with hx|hx|hx
  · have : C L 1 = 3 ∨ C L 1 = 5 ∨ C L 1 = 7 := by omega
    rcases this with hy|hy|hy <;> omega
  · omega
  · omega

theorem eight_cut {L : List (Box 8)} (h : Double L) :
    102 ≤ 19*C L 0 + 14*C L 1 + 4*C L 2 := by
  by_cases he : 19*C L 0 + 14*C L 1 + 4*C L 2 ≤ 102
  · have := eight_tight h he
    omega
  omega

theorem eight_face {L : List (Box 8)} (h : Double L)
    (he : 19*C L 0 + 14*C L 1 + 4*C L 2 = 102) :
    (C L 0 = 0 ∧ C L 1 ≤ 7) ∨ (C L 0 = 2 ∧ C L 1 = 0) := by
  have := eight_tight h (Nat.le_of_eq he)
  omega

end Ternary.Joint
