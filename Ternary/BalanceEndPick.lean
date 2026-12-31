import Ternary.BalanceGateRound

/-! Select one rare letter on each exterior unbalanced axis. -/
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
theorem select (W : Atlas d) (i j l : Fin d) :
    ∃ E e, Free E i j l ∧ Frame W i j l E ∧ Sparse W E e := by
  classical
  let E := fun p => decide (Apart i j l p ∧ ¬Twice (fun s => W s p))
  have b (p : Fin d) (x : E p=true) : Apart i j l p ∧ ¬Twice (fun s => W s p) :=
    of_decide_eq_true x
  have m : Free E i j l := by
    unfold Free
    refine ⟨?_,?_,?_⟩
    · exact decide_eq_false fun h => h.1.1 rfl
    · exact decide_eq_false fun h => h.1.2.1 rfl
    exact decide_eq_false fun h => h.1.2.2 rfl
  have a (p : Fin d) : ∃ x, E p=true → Rare W p x := by
    by_cases z : E p=true
    · apply Classical.byContradiction
      intro k
      apply (b p z).2
      intro x
      apply Classical.byContradiction
      intro w
      refine k ⟨x,fun _ s t r y => ?_⟩
      exact Classical.byContradiction fun n => w ⟨s,t,n,r,y⟩
    exact ⟨0,fun h => (z h).elim⟩
  refine ⟨E,fun p => Classical.choose (a p),m,?_,fun p => Classical.choose_spec (a p)⟩
  intro p t r
  exact Classical.byContradiction fun n => of_decide_eq_false r ⟨t,n⟩

theorem solo {W : Atlas d} {E : Bits d} {e : Colors d} (v : Sparse W E e)
    {s : Six} {p : Fin d} (t : chosen E e (W s) p=true) :
    TagSymmetry.Solo W s p := by
  obtain ⟨b,r⟩ := Bool.and_eq_true_iff.mp t
  exact BalanceMixed.alone (v p b) (of_decide_eq_true r)

end Ternary.BalanceEnd
