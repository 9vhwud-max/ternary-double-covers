import Ternary.PriceAffineCount

/-! Across the two rare labels there are two prescribed active cells. -/
namespace Ternary.PriceAffine
open Cycle Lift
set_option maxHeartbeats 8670000
set_option maxRecDepth 8676

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
open PriceMap (Plane Cross)
theorem transpose {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) : Cross (fun x y => F y x) v u b a t s :=
  ⟨Ne.symm c.ne,fun x y => c.sum y x,c.second,c.first,c.uniqueV,c.uniqueU,
    fun x y => c.col y x,fun x y => c.row y x,c.editV,c.editU⟩

theorem forbidden {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) {w : Six} (h : 0<F (u s) (v t) w) (p : u w=u t) :
    v w≠v s := by
  intro q
  have z := (c.row a b (.inl rfl)).off t c.second
  have y := (c.col a b (.inl rfl)).off s c.first
  have e := c.uniqueU t (Ne.symm c.ne)
  have k := c.uniqueV s c.ne
  rw [c.editU w _ _ a (by grind) (by grind),c.editV w _ _ b (by grind) (by grind)] at h
  rcases two_only (c.sum _ _) c.ne c.first c.second _ h with r|r <;> grind

theorem alternative {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) :
    ∃ w, 0<F (u s) (v t) w ∧ u w=u t ∧ v w=b := by
  obtain ⟨w,p,q⟩ := (c.row (u s) (v t) (.inr rfl)).pick _ (c.uniqueU t (Ne.symm c.ne))
  refine ⟨w,q,p,?_⟩
  have d1 := c.col a b (.inl rfl)
  exact colors (Ne.symm (d1.off s c.first)) (Ne.symm (d1.off t c.second))
    (c.uniqueV s c.ne) (forbidden c q p) ((c.col _ _ (.inr rfl)).off w q)

end Ternary.PriceAffine
