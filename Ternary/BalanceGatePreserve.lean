import Ternary.BalanceSliceLinear

/-! Partial freezing preserves the three-axis signs and costs. -/
namespace Ternary.BalanceGate
open Cycle Lift
set_option maxHeartbeats 8360000
set_option maxRecDepth 8366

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
def Free (E : Bits d) (i j l : Fin d) :=
  E i=false ∧ E j=false ∧ E l=false

theorem cost_faces {E : Bits d} {i j l : Fin d} (b : Free E i j l)
    (W : Atlas d) (g : Tables d) (x : Colors d) :
    costs (faces W g E x) i j l=faces W (costs g i j l) E x := by
  funext s y
  simp only [costs,cube,along,faces,BalanceDefect.edit b.1,
    BalanceDefect.edit b.2.1,BalanceDefect.edit b.2.2]

theorem third_faces {E : Bits d} {i j l : Fin d} (b : Free E i j l)
    (W : Atlas d) (g : Tables d) (x : Colors d) (s : Six) (y : Bits d) :
    third (faces W g E x s) i j l y=third (g s) i j l (mix E (observe (W s) x) y) := by
  simp only [third,bend,slope,faces,BalanceDefect.edit b.1,
    BalanceDefect.edit b.2.1,BalanceDefect.edit b.2.2]

theorem locked_faces {E : Bits d} {i j l : Fin d} (b : Free E i j l)
    (W : Atlas d) {g : Tables d} (x : Colors d) (a : Locked g i j l) :
    Locked (faces W g E x) i j l := by
  intro s
  obtain ⟨z,n,p⟩ := a s
  exact ⟨z,n,fun y => (third_faces b W g x s y).trans (p _)⟩

end Ternary.BalanceGate
