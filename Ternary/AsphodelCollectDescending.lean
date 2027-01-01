import Ternary.AsphodelMomentStep

/-! A finite backwards induction at every threshold. -/
namespace Ternary.AsphodelCollect
open Cycle Lift
set_option maxHeartbeats 16460000
set_option maxRecDepth 16466

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
open AsphodelClean
open AsphodelSteady
open AsphodelMixed
open AsphodelRemainder
open AsphodelMoment
theorem at_distance (h : Double L) (g : Range4 d t (mass L) (haze L)) (n : Nat) :
    ∀ R, t≤R → d<R+n → R*tailMass L R≤19008*t^2*mass L := by
  induction n with
  | zero =>
    intro R _ e
    rw [far L (show d<R from e),Nat.mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    intro R hr e
    have p := g.pos
    exact iterate h g hr (ih (9*R) (by omega) (by omega))

end Ternary.AsphodelCollect
