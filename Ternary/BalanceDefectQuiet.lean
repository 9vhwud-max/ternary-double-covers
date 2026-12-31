import Ternary.BalanceDefectFixed

/-! Local square cancellation survives freezing of the exterior. -/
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
theorem value_faces (W : Atlas d) (g : Tables d) {E : Bits d} {p q : Fin d}
    (x y : Colors d) (a : E p=false) (b : E q=false) (s : Six) :
    value W (faces W g E x) p q y s=value W g p q (mix E x y) s := by
  simp only [value,bend,slope,faces,edit a,edit b,reads]

theorem silent_faces {W : Atlas d} {g : Tables d} {E : Bits d} {p q : Fin d}
    (x : Colors d) (a : E p=false) (b : E q=false) (z : Silent W g p q) :
    Silent W (faces W g E x) p q := by
  intro r t u v k m y
  unfold TagObstruction.joint
  rw [value_faces W g x _ a b,value_faces W g x _ a b]
  exact z r t u v k m _

theorem zero {W : Atlas d} {g : Tables d} {E : Bits d} {p : Fin d}
    (x : Colors d) (a : E p=true) (y : Bits d) (k : Bool) :
    total (faces W g E x) (put y p k)=total (faces W g E x) y := by
  simp only [total,faces,fixed a]

end Ternary.BalanceDefect
