import Ternary.BalanceEqualityReduced

/-! Aggregate the eight entries of a three-axis restriction. -/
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
abbrev Grid := Bool → Bool → Bool → Nat

def good (f : Grid) :=
  f true true true+f true false false+f false true false+f false false true

def bad (f : Grid) :=
  f false false false+f false true true+f true false true+f true true false

def mass (f : Grid) := good f+bad f

def stamp (f : Bits d → Nat) (i j l : Fin d) (x : Bits d) : Grid :=
  fun a b c => f (put (put (put x l c) j b) i a)

def table (f : Bits d → Nat) (i j l : Fin d) : Grid :=
  fun a b c => area (fun x => stamp f i j l x a b c)

theorem parity (f : Bits d → Nat) (i j l : Fin d) (x : Bits d) :
    third f i j l x=(good (stamp f i j l x) : Int)-bad (stamp f i j l x) := by
  simp only [third,bend,slope,good,bad,stamp,Int.natCast_add]
  omega

theorem sum_good (f : Bits d → Nat) (i j l : Fin d) :
    area (fun x => good (stamp f i j l x))=good (table f i j l) := by
  simp only [good,table,Marshjay.add]

theorem sum_bad (f : Bits d → Nat) (i j l : Fin d) :
    area (fun x => bad (stamp f i j l x))=bad (table f i j l) := by
  simp only [bad,table,Marshjay.add]

theorem amount (f : Bits d → Nat) (i j l : Fin d) :
    mass (table f i j l)=area (cube f i j l) := by
  rw [mass,←sum_good,←sum_bad,←Marshjay.add]
  apply congrArg (area (n:=d))
  funext y
  simp only [good,bad,cube,along,stamp]
  omega

end Ternary.BalanceRigid
