import Ternary.IrisGapParity

/-! A parity-enhanced linear cost for small integral deficits. -/
namespace Ternary.IrisGap
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem atWindow (d s q : Nat) (l : s ≤ d) :
    16*s+(d-s)*(1*(q%2)) ≤ 2*(s*q)+d*err q+s*(1*(q%2)) := by
  have := Nat.mul_le_mul_left s (elementary q).2.2
  have := Nat.mul_le_mul_left (d-s) (elementary q).2.1
  have := congrArg (fun t => t*err q) (Nat.sub_add_cancel l)
  grind

theorem linearCost (lo : Floor (d+2)) (h : Mixed A M) (p : 0 < d)
    {g : Nat} (e : A.length+M.length+g=8*2^d) : 2*g*2^d ≤ energy A M := by
  have t := census_mono 1 1 (fun x => atWindow d (stars x) (qty A M x) (stars_le x))
  rw [census_add,census_mul,census_add,census_add,census_mul,census_mul] at t
  have a := flow A M (fun _ => 1)
  unfold bit at a
  have t := Nat.le_trans t (Nat.add_le_add_left a _)
  have f := faceBound lo h
  have m := (moments d).1
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at f m
  have := congrArg (fun t => 2*d*2^d*t) e
  apply Nat.le_of_mul_le_mul_left _ p
  unfold energy
  grind

theorem gap (lo : Floor (d+2)) (h : Mixed A M) (p : 0 < d)
    {g : Nat} (e : A.length+M.length+g=8*2^d) :
    (A.length+M.length)^2 + 2*g*2^d ≤ overlapMass A M + g*g := by
  have := linearCost lo h p e
  have := identity A M e
  omega

theorem all (lo : Floor (d+2)) (h : Mixed A M) (p : 0 < d)
    (lt : A.length+M.length < 8*2^d) :
    (A.length+M.length)^2+2*2^d ≤ overlapMass A M + 1 := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have m := gap lo h p e.symm
  have a : 1 ≤ g := by omega
  rcases Nat.le_total g (2^d) with l|l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    have := Nat.mul_le_mul_left k l
    grind
  have v := variance lo h e.symm
  have : 2*2^d ≤ 3*d*g*g := by
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) p) a
    have := Nat.mul_le_mul t l
    omega
  rw [Nat.pow_two]
  omega

theorem sparse (lo : Floor (d+2)) (h : Mixed A M) (p : 0 < d)
    (near : overlapMass A M + 1 < (A.length+M.length)^2+2*2^d) :
    8*2^d ≤ A.length+M.length :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge (all lo h p lt) near

end Ternary.IrisGap
