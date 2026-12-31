import Ternary.BalanceEqualitySmall

/-! Freeze all the other unbalanced axes without losing the obstruction. -/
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
/-- Only the three distinguished coordinates can be unbalanced after freezing. -/
def patch (W : Atlas d) (E : Bits d) : Atlas d := freeze W E

theorem reduced {W : Atlas d} {g : Tables d} {i j l : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) :
    ∃ E x, Free E i j l ∧ Frame W i j l E ∧
      Exact (patch W E) (faces W g E x) ∧
      bill (costs (faces W g E x) i j l)≤9*2^d := by
  obtain ⟨E,e,b,v,r⟩ := BalanceEnd.select W i j l
  obtain ⟨x,m⟩ := small f h n a b v r
  exact ⟨E,x,b,v,BalanceWeight.preserved h E x,m⟩

theorem outside {W : Atlas d} {E : Bits d} {i j l : Fin d}
    (z : Frame W i j l E) (p : Fin d) (q : Apart i j l p) :
    Twice (fun s => patch W E s p) := by
  cases e : E p
  · simpa only [patch,freeze,e,Bool.false_eq_true,ite_false] using z p q e
  simp only [patch,freeze,e,ite_true]
  exact BalanceLock.balanced 0

end Ternary.BalanceEquality
