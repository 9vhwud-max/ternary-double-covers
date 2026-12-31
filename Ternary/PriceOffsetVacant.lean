import Ternary.PriceAffineCorner

/-! The opposite physical pair forces both tags. -/
namespace Ternary.PriceOffset
open Cycle Lift
set_option maxHeartbeats 8680000
set_option maxRecDepth 8686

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
open PriceAffine (colors alternative transpose two_only pick)
theorem vacant {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) {w : Six} (h : 0<F (u s) (v t) w)
    (l : u w=a) (r : v w=b) : False := by
  obtain ⟨k,p,e,f⟩ := alternative c
  obtain ⟨z,q,g,m⟩ := alternative (transpose c)
  change 0<F (u s) (v t) z at q
  have x := (c.row a b (.inl rfl)).off t c.second
  have y := (c.col a b (.inl rfl)).off s c.first
  have j : k≠z := by grind
  rcases two_only (c.sum _ _) j p q w h with r|r <;> grind

theorem forced {F : Plane} {u v : Six → Hue} {a b : Hue} {s t : Six}
    (c : Cross F u v a b s t) {w : Six} (h : 0<F (u t) (v s) w) :
    u w=u t := by
  have x := (c.row a b (.inl rfl)).off t c.second
  have y := (c.col a b (.inl rfl)).off s c.first
  have r := (c.row a b (.inl rfl)).off s c.first
  have l := (c.col a b (.inl rfl)).off t c.second
  have e := c.uniqueU t (Ne.symm c.ne)
  have m := c.uniqueV s c.ne
  by_cases n : u w=u t
  · exact n
  have p : u w≠u s := by
    intro eq
    have J : w=s := by
      apply Classical.byContradiction
      exact fun k => c.uniqueU w k eq
    subst w
    rw [c.editU s _ _ a e (Ne.symm r)] at h
    exact (c.col a (v s) (.inl rfl)).off s h rfl
  have a0 : u w=a := colors (Ne.symm r) (Ne.symm x) (Ne.symm e) p n
  rw [c.editU w _ _ (u s) (Ne.symm n) (Ne.symm p)] at h
  have b1 := (c.col (u s) (v s) (.inr rfl)).off w h
  have b2 : v w≠v t := c.uniqueV w (by grind)
  have b0 : v w=b := colors (Ne.symm y) (Ne.symm l) m b1 b2
  rw [c.editV w _ _ (v t) (Ne.symm b1) (Ne.symm b2)] at h
  exact False.elim (vacant c h a0 b0)

end Ternary.PriceOffset
