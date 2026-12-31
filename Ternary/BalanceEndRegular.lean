import Ternary.BalanceEndPick

/-! Each cost is affine in the selected exterior bits. -/
namespace Ternary.BalanceEnd
open Cycle Lift
set_option maxHeartbeats 8370000
set_option maxRecDepth 8376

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
open BalanceSlice (Frame)
open BalanceGate (Free)
open BalanceFloor (chosen)
open BalanceCharge (projected)
open BalanceCost (upper)
open TagSix (Rare)
open BalanceMixed (Sparse)
theorem regular {W : Atlas d} {g : Tables d} {i j l : Fin d}
    {E : Bits d} {e : Colors d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (v : Sparse W E e) (s : Six) :
    Flat (chosen E e (W s)) (costs g i j l s) := by
  intro p q u z w x
  by_cases b : Apart i j l p
  · by_cases c : Apart i j l q
    · apply TagCritical.commute (g s) b c _ x
      intro y
      exact Classical.byContradiction fun k =>
        TagGeometry.no_link (t:=s) f h n a b c ⟨u,solo v z,solo v w,y,k⟩
    exact TagAffine.internal _ (.inr c) u x
  exact TagAffine.internal _ (.inl b) u x

end Ternary.BalanceEnd
