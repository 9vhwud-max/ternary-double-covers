import Ternary.TernLabelSwitch

/-! Restricting a line-even probe, including the starred branch. -/
namespace Ternary.TernTrace
open Cycle Lift
set_option maxHeartbeats 11590000
set_option maxRecDepth 11596

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
open TernTest (pairs)
theorem first {P : Set (n+1)} (u : Even P) : IbisThree.trace P=IbisPrice.nil n := by
  funext x
  have e (b : Fin 3) : TraceLine.set (grow 0 x) 0 b=grow b x := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => rw [TraceLine.there (Fin.succ_ne_zero j)]; simp
  have t := u (grow 0 x) 0
  rw [e,e,e] at t
  exact t

theorem part {P : Set (n+1)} (u : Even P) (a : Fin 3) : Even (IbisLift.part P a) := by
  intro x i
  have e (b : Fin 3) :
      TraceLine.set (grow a x) i.succ b=grow a (TraceLine.set x i b) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [IbisCarry.first]; simp
    | succ j => simp [TraceLine.set]
  have t := u (grow a x) i.succ
  rw [e,e,e] at t
  exact t

end Ternary.TernTrace
