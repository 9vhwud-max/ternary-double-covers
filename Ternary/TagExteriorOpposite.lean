import Ternary.TagExteriorConserve

/-! A nonzero mixed difference fills all four opposite cells. -/
namespace Ternary.TagExterior
open Cycle Lift
set_option maxHeartbeats 7790000
set_option maxRecDepth 7796

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagBlock (Link)

def Square (W : Atlas d) (t : Six) (i j : Fin d) :=
  ∀ a b, a≠W t i → b≠W t j → ∃ v, W v i=a ∧ W v j=b

theorem outside {W : Atlas d} {g : Tables d} {i j : Fin d} {t u : Six}
    (r : Link W g t i j) (p : u≠t) (x : Colors d) (a b : Hue)
    (z : ¬(W u i=a ∧ W u j=b)) :
    plane W g i j t x a b u=0 :=
  Skyjay.cancel _ _ _ _ _ _ _ _ _ (r.left u p) (r.right u p) z

theorem occupied {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (h : Exact W g) (r : Link W g t i j) : Square W t i j := by
  intro a b p q
  obtain ⟨x,v⟩ := r.active
  apply Classical.byContradiction
  intro n
  let y := paint (W t) x
  let f := plane W g i j t y a b
  have inv : int6 f=0 := conserved h i j t y a b
  have z : f=fun j => if j=t then f t else 0 := by
    funext u
    by_cases m : u=t
    · subst u;rw [ite_eq_left rfl]
    rw [ite_eq_right m]
    exact outside r m y a b (fun w => n ⟨_,w⟩)
  have w : f t=0 := (single t (f t)).symm.trans ((congrArg int6 z).symm.trans inv)
  have e := (direct W g i j t y a b p q).symm.trans w
  apply v
  simpa only [value,y,observe_paint] using e

end Ternary.TagExterior
