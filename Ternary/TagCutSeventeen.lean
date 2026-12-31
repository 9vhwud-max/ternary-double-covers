import Ternary.TagPolarityAggregate

/-! Eleven units of local bill plus six of common floor. -/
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
theorem seventeen {W : Atlas d} {g : Tables d} {i j l : Fin d} {e : Colors d}
    (h : Exact W g) (a : Locked g i j l)
    (p : ∀ s, Flat (special e (W s)) (costs g i j l s)) :
    17*2^d≤16*bill g := by
  have m := TagPolarity.collect W (costs g i j l) e p (fun _ => 1)
    (floor_one a) 11 (TagFormula.local_bill h i j l)
  rw [TagFormula.whole] at m
  change 17*2^d≤2*(8*bill g) at m
  omega

theorem strict {W : Atlas d} {g : Tables d} {e : Colors d}
    (f : Full W) (h : Exact W g) (z : Light W e) : 2^d<bill g := by
  apply Nat.lt_of_not_le
  intro n
  obtain ⟨t,i,j,r⟩ := TagBlock.find h z n
  obtain ⟨l,a⟩ := TagMap.capture f h r n
  have m := seventeen h a.lock (TagAffine.flat f h n a z)
  have v := Nat.two_pow_pos d
  omega

end Ternary.TagCut
