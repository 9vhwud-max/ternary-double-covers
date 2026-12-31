import Ternary.TagGapCollision

/-! Matching a single mixed difference to four cells on five other slots. -/
namespace Ternary.TagSymmetry
open Cycle Lift
set_option maxHeartbeats 7810000
set_option maxRecDepth 7816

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
open TagExterior (Square value plane)
open TagGap (DoubleCell)

theorem opposite {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    {s : Six} (z : s≠t) (m : s≠u) (n : s≠v) (x : Colors d) :
    value W g i j x t+value W g i j x s=0 := by
  let f := plane W g i j t x (W s i) (W s j)
  have e : int6 f=0 := TagExterior.conserved h i j t x _ _
  have a : f t=value W g i j x t :=
    TagExterior.direct _ _ _ _ _ _ _ _ (r.left s z) (r.right s z)
  have b : f s=value W g i j x s := TagExterior.back r z x
  have y (l : Six) (p : l≠t) (q : l≠s) : f l=0 := by
    apply TagExterior.outside r p
    rintro ⟨w,k⟩
    exact q (TagGap.isolated c z p m n w.symm k.symm).symm
  rw [TagProjection.two (Ne.symm z) f y,a,b] at e
  exact e

theorem paired {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (x : Colors d) :
    value W g i j x t+value W g i j x u+value W g i j x v=0 := by
  let f := plane W g i j t x (W u i) (W u j)
  have e : int6 f=0 := TagExterior.conserved h i j t x _ _
  have a : f t=value W g i j x t :=
    TagExterior.direct _ _ _ _ _ _ _ _ (r.left u c.ut) (r.right u c.ut)
  have b : f u=value W g i j x u := TagExterior.back r c.ut x
  have d1 : f v=value W g i j x v := by
    unfold f
    rw [c.fst,c.snd]
    exact TagExterior.back r c.vt x
  have y (l : Six) (p : l≠t) (q : l≠u) (m : l≠v) : f l=0 := by
    apply TagExterior.outside r p
    rintro ⟨w,k⟩
    exact q (c.apart _ _ p c.ut m c.edge w k)
  rw [TagProjection.three (Ne.symm c.ut) (Ne.symm c.vt) c.edge f y,a,b,d1] at e
  exact e

end Ternary.TagSymmetry
