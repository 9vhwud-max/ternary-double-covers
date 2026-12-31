import Ternary.TagGeometryTwoValues

/-! No link may have both endpoints outside a captured triple. -/
namespace Ternary.TagGeometry
open Cycle Lift
set_option maxHeartbeats 7900000
set_option maxRecDepth 7906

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
theorem no_link {W : Atlas d} {g : Tables d} {i j l p q : Fin d} {t : Six}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (b : Apart i j l p) (c : Apart i j l q) :
    ¬Link W g t p q := by
  intro r
  obtain ⟨v,z⟩ := TagFamily.outside f h n a b c r
  obtain ⟨x,y,u⟩ := TagGap.pair h r
  have li : l≠i := fun e => a.mid (e.symm ▸ a.fst)
  have lj : l≠j := fun e => a.mid (e.symm ▸ a.snd)
  have pay (s : Six) (m : s≠x) (o : s≠y) : 2*2^d≤8*area (g s) := by
    apply split_cost _ b c (TagFamily.pin h r u z s m o) li lj (floor_one a.lock s)
    obtain ⟨w,wn,we⟩ := v s
    intro k
    rw [we]
    exact wn
  have u1 := four_plus g u.edge (2*2^d) 8 pay
  have u2 := base a.lock x
  have u3 := base a.lock y
  have u4 : 0<2^d := Nat.pow_pos (by decide)
  omega

end Ternary.TagGeometry
