import Ternary.BalanceSliceOuter

/-! The sum of the six three-axis costs is affine after partial freezing. -/
namespace Ternary.BalanceSlice
open Cycle Lift
set_option maxHeartbeats 8350000
set_option maxRecDepth 8356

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
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagRelation (Moves Shape same_letter)
open TagChoice (third read3 compare)
open TagRank (Locked)
open TagSymmetry (Exclusive)
open TagMap (Triple)
open TagInduction (cube base floor_one)
open TagCritical (Apart)
open TagFamily (Pinned)
open BalanceExterior (Local)
open BalancePolar (Silent)
open BalanceShared (Corner same shape duo)
open BalanceZero (exclusive locked)
open BalanceWeight (mix freeze faces Outside)
open TagFormula (costs fill)
open TagAngle (Linear)
open Fernjay (erase mirror)
open Sandjay (along)
theorem commute (g : Tables d) (i j l : Fin d) :
    total (costs g i j l)=cube (total g) i j l := by
  funext x
  unfold total costs
  simp only [←TagFormula.size]
  exact (area6 (fun s y => g s (fill i j l x y))).symm

theorem linear {W : Atlas d} {g : Tables d} {E : Bits d} {i j l : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (v : Frame W i j l E) (x : Colors d) :
    Linear (total (costs (faces W g E x) i j l)) := by
  rw [commute]
  intro p q e y
  by_cases b : Apart i j l p
  · by_cases c : Apart i j l q
    · exact TagCritical.commute _ b c (outer f h n a v x b c e) y
    exact TagAffine.internal _ (.inr c) e y
  exact TagAffine.internal _ (.inl b) e y

end Ternary.BalanceSlice
