import Ternary.BalanceRigidSigned

/-! Ordered physical letters read the three Boolean indices. -/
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
def three (i j l : Fin d) : Bits d := fun p => decide (p=i ∨ p=j ∨ p=l)

def inspect3 {α : Type} (i j l : Fin d) (x : Fin d → α) (a b c : α) :=
  put (put (put x l c) j b) i a

theorem read_three (w x : Colors d) (i j l : Fin d) (a b c : Hue) (y : Bits d) :
    mix (three i j l) (observe w (inspect3 i j l x a b c)) y=
      inspect3 i j l y (decide (a=w i)) (decide (b=w j)) (decide (c=w l)) := by
  funext p
  by_cases u : p=i
  · subst p; simp [inspect3,mix,three,observe,put]
  by_cases v : p=j
  · subst p; simp [inspect3,mix,three,observe,put,u]
  by_cases z : p=l
  · subst p; simp [inspect3,mix,three,observe,put,u,v]
  simp [inspect3,mix,three,put,u,v,z]

def at3 (F : Grid) (x y z a b c : Hue) :=
  F (decide (a=x)) (decide (b=y)) (decide (c=z))

theorem transform (W : Atlas d) (g : Tables d) (i j l : Fin d)
    (x : Colors d) (a b c : Hue) (s : Six) :
    area (faces W g (three i j l) (inspect3 i j l x a b c) s)=
      at3 (table (g s) i j l) (W s i) (W s j) (W s l) a b c := by
  unfold at3 table
  apply congrArg (area (n:=d))
  funext y
  unfold faces
  rw [read_three]
  rfl

end Ternary.BalanceMatch
