import Ternary.TernDriftCombine

/-! Full correction even when the visible set is empty. -/
namespace Ternary.TernCross
open Cycle Lift
set_option maxHeartbeats 11570000
set_option maxRecDepth 11576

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
theorem atLeast (h : Double L) : 2≤L.length := by
  let x : Pt n := fun _ => 0
  rw [←h (point x)]
  clear h
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    change hit b (point x)+tally L (point x)≤L.length+1
    have e := TernWave.modTwo b x
    omega

theorem all (L : List (Box n)) : pairs L≤L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    change TernTest.flag b + pairs L≤L.length+1
    unfold TernTest.flag
    split <;> omega

theorem uniform (h : Double L) (u : Visible L X) :
    2*2^n+(pairs L-2)+(2-pairs L)≤L.length+2*rank (comp X) := by
  by_cases v : Live X
  · exact TernDrift.feedback (TernShift.even h) u v
  rw [IbisNonzero.dead v,show comp (IbisPrice.nil n)=IbisPrice.full n from rfl,
    IbisPrice.whole]
  have i := atLeast h
  have j := all L
  omega

end Ternary.TernCross
