import Ternary.JadeSliceFace
import Ternary.IrisLimit

/-! Keeping the entire merger contribution in the parity bound. -/
namespace Ternary.JadeSlice
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip IrisGap
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box (d+3))} {r : Fin d → Fin 3 → Nat}

theorem cap (lo : Floor (d+2)) (h : Mixed A M) (p : 0 < d)
    (good : Valid A M r) {g : Nat} (e : A.length+M.length+g=8*2^d) :
    savings r+2*d*g ≤ 4*d*2^d ∧ g ≤ 2*2^d := by
  have t := moment lo h good
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at t
  have b : savings r+2*d*g ≤ 4*d*2^d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    have := congrArg (fun z => 2*d*2^d*z) e
    grind
  refine ⟨b,?_⟩
  apply Nat.le_of_mul_le_mul_left _ p
  grind

private theorem atWindow (d s q : Nat) (l : s ≤ d) :
    16*s+(d-s)*(1*(q%2)) ≤ 2*(s*q)+d*err q+s*(1*(q%2)) := by
  have := Nat.mul_le_mul_left s (elementary q).2.2
  have := Nat.mul_le_mul_left (d-s) (elementary q).2.1
  have := congrArg (fun t => t*err q) (Nat.sub_add_cancel l)
  grind

theorem linearCost (lo : Floor (d+2)) (h : Mixed A M)
    (good : Valid A M r) {g : Nat} (e : A.length+M.length+g=8*2^d) : (2*d*g+savings r)*2^d ≤ d*energy A M := by
  have t := census_mono 1 1 (fun x => atWindow d (stars x) (qty A M x) (stars_le x))
  rw [census_add,census_mul,census_add,census_add,census_mul,census_mul] at t
  have a := flow A M (fun _ => 1)
  unfold bit at a
  have t := Nat.le_trans t (Nat.add_le_add_left a _)
  have f := moment lo h good
  have m := (moments d).1
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at f m
  have := congrArg (fun t => 2*d*2^d*t) e
  unfold energy
  grind

theorem gap (lo : Floor (d+2)) (h : Mixed A M)
    (good : Valid A M r) {g : Nat} (e : A.length+M.length+g=8*2^d) :
    d*(A.length+M.length)^2 + (2*d*g+savings r)*2^d ≤ d*(overlapMass A M + g*g) := by
  have := linearCost lo h good e
  have := congrArg (fun x => d*x) (identity A M e)
  simp only [Nat.mul_add] at *
  omega


theorem linearOne (lo : Floor (d+2)) (h : Mixed A M) (p : 0 < d)
    (good : Valid A M r) (lt : A.length+M.length < 8*2^d) :
    d*(A.length+M.length)^2 + (2*d+savings r)*2^d ≤ d*(overlapMass A M + 1) := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have a : 1 ≤ g := by omega
  have m := gap lo h good e.symm
  rcases Nat.le_total g (2^d) with l|l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    have := Nat.mul_le_mul_left (d*k) l
    grind
  have v := variance lo h e.symm
  have b := Nat.mul_le_mul_left d l
  have := (cap lo h p good e.symm).1
  have q : savings r ≤ 2*d*2^d := by grind
  have u : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0<2) p
  have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) p) l) l
  have := Nat.mul_le_mul_left d (Nat.le_trans (Nat.add_le_add_left t _) v)
  have := Nat.mul_le_mul_right (2^d) q
  have := Nat.mul_le_mul_left (d*2^d) u
  grind

end Ternary.JadeSlice
