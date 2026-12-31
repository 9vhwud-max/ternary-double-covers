import Ternary.TagAffineInternal

/-! The six cube cost tables are affine on each rare-letter fibre. -/
namespace Ternary.TagAffine
open Cycle Lift
set_option maxHeartbeats 7930000
set_option maxRecDepth 7936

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
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
open TagFamily (Pinned)
open TagFormula (costs)
theorem flat {W : Atlas d} {g : Tables d} {i j l : Fin d} {e : Colors d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (r : Light W e) (s : Six) :
    Flat (special e (W s)) (costs g i j l s) := by
  intro p q u v w x
  by_cases b : Apart i j l p
  · by_cases c : Apart i j l q
    · apply TagCritical.commute (g s) b c _ x
      intro y
      exact Classical.byContradiction fun z =>
        TagGeometry.no_link (t:=s) f h n a b c
          ⟨u,TagBlock.alone r v,TagBlock.alone r w,y,z⟩
    exact internal _ (.inr c) u x
  exact internal _ (.inl b) u x

end Ternary.TagAffine
