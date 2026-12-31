import Ternary.TagCutSeventeen

/-! Six templates with a rare letter in every full column. -/
namespace Ternary.TagCut
open Cycle Lift
set_option maxHeartbeats 7950000
set_option maxRecDepth 7956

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
open Fernjay (erase mirror)
theorem list_bound {W : Atlas d} {L : List (Box d)} {e : Colors d}
    (f : Full W) (p : Bronzejay.Uses L W) (h : Double L) (z : Light W e) :
    2^d<L.length := by
  obtain ⟨g,b,v⟩ := TagBlock.build L W p
  have a : Exact W g := fun x => (v x).trans (h _)
  rw [←b]
  exact strict f a z

theorem rare_bound {W : Atlas d} {L : List (Box d)}
    (f : Full W) (p : Bronzejay.Uses L W) (h : Double L)
    (z : ∀ i, ∃ a, TagSix.Rare W i a) : 2^d<L.length := by
  let e : Colors d := fun i => Classical.choose (z i)
  exact list_bound f p h (e:=e) (fun i => Classical.choose_spec (z i))

end Ternary.TagCut
