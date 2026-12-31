import Ternary.BalanceExtendCompact

/-! A dimension-free finite price test for every locked triple. -/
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
theorem positive {g : Tables d} {i j l : Fin d} (a : Locked g i j l) :
    ∃ S, Positive g i j l S := by
  let S := fun s => decide (0<third (g s) i j l (fun _ => false))
  refine ⟨S,?_⟩
  intro s x
  obtain ⟨z,n,k⟩ := a s
  unfold S
  rw [k,k]
  split
  · rename_i t
    exact of_decide_eq_true t
  rename_i t
  have h : ¬0<z := by simpa using t
  omega

theorem reduction {W : Atlas d} {g : Tables d} {i j l : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) :
    ∃ S F, Positive g i j l S ∧ Cheap W i j l S (2^d) F := by
  obtain ⟨S,p⟩ := positive a.lock
  obtain ⟨F,c⟩ := compact f h n a p
  exact ⟨S,F,p,c⟩

end Ternary.BalanceExtend
