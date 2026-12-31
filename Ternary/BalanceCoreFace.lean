import Ternary.TagJointHalf

/-! The two faces of a quadratic table have parallel first differences. -/
namespace Ternary.BalanceCore
open Cycle Lift
set_option maxHeartbeats 8070000
set_option maxRecDepth 8076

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
open TagMass (total)
open TagJoint (flip)
open TagAngle (Quad Linear)
open TagObstruction (Pattern)
open Bronzejay (Balanced)
def part (f : Bits (d+1) → Nat) (b : Bool) (y : Bits d) := f (grow b y)

theorem insert (x : Bits d) (b : Bool) (i : Fin d) (a : Bool) :
    put (grow b x) i.succ a=grow b (put x i a) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    have n : (0 : Fin (d+1))≠i.succ := fun e => Nat.succ_ne_zero i.val (congrArg Fin.val e.symm)
    rw [other _ _ n,start,start]
  | succ j => simp [put,tail]

theorem first (x : Bits d) (b a : Bool) :
    put (grow b x) 0 a=grow a x := by
  funext j
  cases j using Fin.cases with
  | zero => rw [self,start]
  | succ j =>
    have n : j.succ≠0 := fun e => Nat.succ_ne_zero j.val (congrArg Fin.val e)
    rw [other _ _ n,tail,tail]

theorem smaller {f : Bits (d+1) → Nat} (p : Quad f) (b : Bool) : Quad (part f b) := by
  intro i j n x y
  have q := p i.succ j.succ (fun z => n (Fin.succ_inj.mp z)) (grow b x) (grow b y)
  simpa only [bend,slope,part,insert] using q

theorem parallel {f : Bits (d+1) → Nat} (p : Quad f) (i : Fin d) (x y : Bits d) :
    slope (part f true) i x-slope (part f false) i x=
      slope (part f true) i y-slope (part f false) i y := by
  have v : i.succ≠0 := fun e => Nat.succ_ne_zero i.val (congrArg Fin.val e)
  have q := p i.succ 0 v (grow true x) (grow true y)
  simpa only [bend,slope,part,first,insert] using q

end Ternary.BalanceCore
