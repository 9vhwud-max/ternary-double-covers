import Ternary.BalanceMatchRead

/-! All twenty-seven physical points have the three-halves floor. -/
namespace Ternary.BalanceMatch
open Cycle Lift
set_option maxHeartbeats 8410000
set_option maxRecDepth 8416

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
def Physical (W : Atlas d) (i j l : Fin d) (T : Nat) (F : Six → Grid) :=
  ∀ a b c, 3*T≤2*sum6 (fun s => at3 (F s) (W s i) (W s j) (W s l) a b c)

theorem price {W : Atlas d} {g : Tables d} {i j l : Fin d}
    (h : Exact W g) (z : ∀ p, Apart i j l p → Twice (fun s => W s p)) :
    Physical W i j l (2^d) (fun s => table (g s) i j l) := by
  have p : Outside W (three i j l) := by
    intro k e
    have n := of_decide_eq_false e
    exact z k ⟨fun a => n (.inl a),fun b => n (.inr (.inl b)),fun c => n (.inr (.inr c))⟩
  intro a b c
  have u := BalanceWeight.fixed_cost h p (inspect3 i j l (fun _ => 0) a b c)
  simp only [bill,transform] at u
  exact u

theorem original {W : Atlas d} {E : Bits d} {i j l : Fin d} {F : Six → Grid} {T : Nat}
    (e : Free E i j l) (p : Physical (patch W E) i j l T F) :
    Physical W i j l T F := by
  simpa only [Physical,patch,freeze,e.1,e.2.1,e.2.2,Bool.false_eq_true,ite_false] using p

end Ternary.BalanceMatch
