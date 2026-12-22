import Ternary.NovaPointSplit

/-! Distance-weighted actual intersections bound the odd half-trace of
an all-pair even list. -/
namespace Ternary.NovaPoint
open Lower Chart CometCore HaloAxis KiteFace Beacon SupportCode CometInd
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)}

theorem bound (p : ∀ t, tally A t % 2 = 0) (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v) :
    6*CometCore.weight A ≤ 3*2^d*A.length +
      2*duos A (fun b c => dist b c * jointSize b c) := by
  change 6*CometCore.weight A ≤ 3*2^d*A.length + 2*duos A price
  induction d with
  | zero =>
    have t := LimeChecker.bound p (fun i => Fin.elim0 i)
    simp at t ⊢;omega
  | succ d ih =>
    have k (v) := ih (LimeProfile.fixed p 0 v) (child a 0 v)
    have q := free p 0 (a 0)
    have z := congrArg (fun l => 2^d*l) (lengths 0 (a 0))
    rw [LimeHue.splitWeight A 0,Nat.pow_succ,split (a 0)]
    have := k 0;have := k 1;have := k 2
    simp only [sum3,Nat.mul_add,←Nat.mul_assoc] at *
    grind

theorem affine (r : Nat) : 8*r ≤ 16+2^r := by
  induction r with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    by_cases e : n < 3
    · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide
    have t : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ n by omega)
    omega

theorem line (b c : Box d) : 8*price b c ≤ 16*jointSize b c + 2^d := by
  have t := Nat.mul_le_mul_right (jointSize b c) (affine (dist b c))
  rw [Nat.mul_assoc,Nat.add_mul] at t
  have := pairDiscount b c;unfold price;omega

theorem linear (A : List (Box d)) :
    16*duos A price + 2^d*A.length ≤ 32*duos A jointSize + 2^d*(A.length*A.length) := by
  induction A with
  | nil => simp [duos]
  | cons a A ih =>
    have p := total_le A _ _ (fun b _ => line a b)
    rw [total_plus,total_const,total_scale,total_scale] at p
    rw [duos,duos,List.length_cons]
    grind

theorem estimate (p : ∀ t, tally A t % 2 = 0) (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v) :
    48*CometCore.weight A ≤ 23*2^d*A.length +
      32*duos A jointSize + 2^d*(A.length*A.length) := by
  have t := bound p a
  have z := linear A
  unfold price at z
  grind

end Ternary.NovaPoint
