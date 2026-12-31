import Ternary.BalanceMatchPrice

/-! Forty-eight nonnegative entries capture the obstruction. -/
namespace Ternary.BalanceExtend
open Cycle Lift
set_option maxHeartbeats 8420000
set_option maxRecDepth 8426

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
open BalanceRigid (Grid Signed good bad mass stamp table)
open BalanceEquality (patch)
open BalanceMatch (Physical at3)
def Positive (g : Tables d) (i j l : Fin d) (S : Six → Bool) :=
  ∀ s x, if S s then 0<third (g s) i j l x else third (g s) i j l x<0

def Cheap (W : Atlas d) (i j l : Fin d) (S : Six → Bool) (T : Nat) (F : Six → Grid) :=
  Physical W i j l T F ∧ sum6 (fun s => mass (F s))≤9*T ∧ ∀ s, Signed T (F s) (S s)

theorem direct {E : Bits d} {i j l : Fin d} {S : Six → Bool} {g : Tables d}
    (m : Free E i j l) (W : Atlas d) (x : Colors d) (p : Positive g i j l S) :
    Positive (faces W g E x) i j l S := by
  intro s y
  rw [BalanceGate.third_faces m]
  exact p s _

theorem compact {W : Atlas d} {g : Tables d} {i j l : Fin d} {S : Six → Bool}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (p : Positive g i j l S) :
    ∃ F, Cheap W i j l S (2^d) F := by
  obtain ⟨E,x,b,v,c,r⟩ := BalanceEquality.reduced f h n a
  refine ⟨fun s => table (faces W g E x s) i j l,?_,?_,?_⟩
  · exact BalanceMatch.original b (BalanceMatch.price c (BalanceEquality.outside v))
  · simp only [BalanceRigid.amount]
    exact r
  intro s
  exact BalanceRigid.convert_sign _ _ _ _ _ (direct b W x p s)

end Ternary.BalanceExtend
