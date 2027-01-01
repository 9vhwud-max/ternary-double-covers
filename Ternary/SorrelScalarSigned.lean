import Ternary.SorrelOrderPowers

/-! Signed intervals under products and sums. -/
namespace Ternary.SorrelScalar
open Cycle Lift
set_option maxHeartbeats 13720000
set_option maxRecDepth 13726

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
def Bound (x r : Rat) : Prop := -r≤x ∧ x≤r

theorem Bound.pos (h : Bound a b) : 0≤b := by unfold Bound at h; grind

theorem Bound.weaken (h : Bound a b) (t : b≤c) : Bound a c := by
  exact ⟨Rat.le_trans (Rat.neg_le_neg t) h.1,Rat.le_trans h.2 t⟩

theorem Bound.nonneg (p : 0≤b) : Bound b b := by unfold Bound; grind

theorem Bound.zero : Bound 0 0 := nonneg Rat.le_refl

theorem Bound.add (h : Bound a b) (k : Bound c d) : Bound (a+c) (b+d) := by
  exact ⟨by rw [Rat.neg_add]; exact addLe h.1 k.1,addLe h.2 k.2⟩

theorem Bound.neg (h : Bound a b) : Bound (-a) b := by
  unfold Bound at *
  grind

theorem Bound.mul (h : Bound a b) (k : Bound c d) : Bound (a*c) (b*d) := by
  have u := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.mp h.2)
    (Rat.le_iff_sub_nonneg _ _ |>.mp k.2)
  have v := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.mp h.1)
    (Rat.le_iff_sub_nonneg _ _ |>.mp k.1)
  have s := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.mp h.2)
    (Rat.le_iff_sub_nonneg _ _ |>.mp k.1)
  have t := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.mp h.1)
    (Rat.le_iff_sub_nonneg _ _ |>.mp k.2)
  have i : 0≤2*(a*c+b*d) := by
    rw [show 2*(a*c+b*d)=(b-a)*(d-c)+(a- -b)*(c- -d) by grind]
    exact Rat.add_nonneg u v
  have j : 0≤2*(b*d-a*c) := by
    rw [show 2*(b*d-a*c)=(b-a)*(c- -d)+(a- -b)*(d-c) by grind]
    exact Rat.add_nonneg s t
  unfold Bound
  grind

end Ternary.SorrelScalar
