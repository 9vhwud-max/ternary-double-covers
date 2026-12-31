import Ternary.TagCriticalDisjoint

/-! A second link away from the first cube must move on its third axis. -/
namespace Ternary.TagFamily
open Cycle Lift
set_option maxHeartbeats 7890000
set_option maxRecDepth 7896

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
theorem forced {W : Atlas d} {g : Tables d} {i j l p q z : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (b : Apart i j l p) (c : Apart i j l q)
    (r : Link W g t p q) (m : Moves W g t p q z) : z=l := by
  have k := TagRank.different f h r m
  have zi : z≠i := by intro e; subst z; exact k a.fst
  have zj : z≠j := by intro e; subst z; exact k a.snd
  apply Classical.byContradiction
  intro e
  have u := TagCritical.collide a.lock (TagRank.rigid f h r m) b c ⟨zi,zj,e⟩
  have v : 0<2^d := Nat.pow_pos (by decide)
  omega

theorem outside {W : Atlas d} {g : Tables d} {i j l p q : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (b : Apart i j l p) (c : Apart i j l q)
    (r : Link W g t p q) : Locked g p q l ∧ (∀ z, Moves W g t p q z → z=l) := by
  obtain ⟨z,m⟩ := TagMap.must_move h r n
  have u := forced f h n a b c r m
  subst z
  exact ⟨TagRank.rigid f h r m,fun _ y => forced f h n a b c r y⟩

end Ternary.TagFamily
