import Ternary.BalancePairsCredit

/-! A cheap face is forced by a locked triple. -/
namespace Ternary.BalanceEquality
open Cycle Lift
set_option maxHeartbeats 8390000
set_option maxRecDepth 8396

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
theorem small {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    {i j l : Fin d} (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (b : Free E i j l) (v : Frame W i j l E)
    (r : Sparse W E e) : ∃ x, bill (costs (faces W g E x) i j l)≤9*2^d := by
  apply Classical.byContradiction
  intro z
  have m (x : Colors d) : 10*2^d≤bill (faces W (costs g i j l) E x) := by
    rw [←BalanceGate.cost_faces b]
    exact BalanceGate.round (BalanceGate.locked_faces b W x a.lock)
      (BalanceSlice.linear f h n a v x)
      (Nat.lt_of_not_le fun y => z ⟨x,y⟩)
  have q := BalancePairs.paid W (costs g i j l) E e m
  have t := BalancePairs.mirror_bill (W:=W) (E:=E) (e:=e) (g:=costs g i j l)
    (BalanceEnd.regular f h n a r)
  have u := BalancePairs.reserve h a.lock E e
  rw [TagFormula.whole] at t
  omega

end Ternary.BalanceEquality
