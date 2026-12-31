import Ternary.BalanceLightSilent

/-! Exactness under freezing with the original array left intact. -/
namespace Ternary.BalanceDefect
open Cycle Lift
set_option maxHeartbeats 8340000
set_option maxRecDepth 8346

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
theorem reads (w : Colors d) (E : Bits d) (x y : Colors d) :
    mix E (observe w x) (observe w y)=observe w (mix E x y) := by
  funext i
  cases e : E i <;> simp [mix,observe,e]

theorem exact_faces {W : Atlas d} {g : Tables d} (c : Exact W g)
    (E : Bits d) (x : Colors d) : Exact W (faces W g E x) := by
  intro y
  simp only [faces,reads]
  exact c _

theorem edit {E : Bits d} {p : Fin d} (e : E p=false) (u x : Bits d) (b : Bool) :
    mix E u (put x p b)=put (mix E u x) p b := by
  funext i
  by_cases a : i=p
  · simp [mix,put,a,e]
  simp [mix,put,a]

theorem fixed {E : Bits d} {p : Fin d} (e : E p=true) (u x : Bits d) (b : Bool) :
    mix E u (put x p b)=mix E u x := by
  funext i
  by_cases a : i=p
  · simp [mix,a,e]
  simp [mix,put,a]

end Ternary.BalanceDefect
