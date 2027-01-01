import Ternary.SorrelVisualPatch

/-! Recovering physical volume from a uniformly filled face. -/
namespace Ternary.SorrelVisual
open Cycle Lift
set_option maxHeartbeats 14960000
set_option maxRecDepth 14966

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
theorem free (s : Side) (z : Rat) :
    3*(third*((s.hit 0:Rat)*z+s.hit 1*z+s.hit 2*z))=(span none s:Rat)*z := by
  rw [←Rat.mul_assoc,thirds,Rat.one_mul,←side]
  grind

theorem occurrence (x : Face n) (b : Box n) :
    3^count x * avg (n:=n) (fun y => (hit b (patch x y):Rat))=vol x b := by
  induction n with
  | zero => change (3:Rat)^0*1=1; decide +kernel
  | succ n ih =>
    rw [count,vol,Rat.natCast_mul,avg]
    simp only [hit,patch,Rat.natCast_mul,SorrelProfile.scale]
    cases e : x.1 with
    | none =>
      simp only [Option.isNone,ite_true,Option.getD,Rat.pow_succ]
      rw [Rat.mul_assoc,free,←ih x.2 b.2]
      grind
    | some a =>
      simp only [Option.isNone,Bool.false_eq_true,ite_false,Option.getD,span]
      rw [frozen,←ih x.2 b.2]
      grind

end Ternary.SorrelVisual
