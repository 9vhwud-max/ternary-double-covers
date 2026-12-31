import Ternary.BalanceRigidGrid

/-! A locked sign gives a full unit of imbalance in the aggregated grid. -/
namespace Ternary.BalanceRigid
open Cycle Lift
set_option maxHeartbeats 8400000
set_option maxRecDepth 8406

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
def Signed (T : Nat) (f : Grid) (s : Bool) :=
  if s then bad f+T≤good f else good f+T≤bad f

theorem convert_sign (f : Bits d → Nat) (i j l : Fin d) (s : Bool)
    (p : ∀ x, if s then 0<third f i j l x else third f i j l x<0) :
    Signed (2^d) (table f i j l) s := by
  cases s
  · have a (x : Bits d) : good (stamp f i j l x)+1≤bad (stamp f i j l x) := by
      have k := p x
      simp only [Bool.false_eq_true,ite_false,parity] at k
      omega
    have k := mono _ _ a
    rw [Marshjay.add,Marshjay.const,Nat.mul_one,sum_good,sum_bad] at k
    exact k
  have a (x : Bits d) : bad (stamp f i j l x)+1≤good (stamp f i j l x) := by
    have k := p x
    simp only [ite_true,parity] at k
    omega
  have k := mono _ _ a
  rw [Marshjay.add,Marshjay.const,Nat.mul_one,sum_good,sum_bad] at k
  exact k

end Ternary.BalanceRigid
