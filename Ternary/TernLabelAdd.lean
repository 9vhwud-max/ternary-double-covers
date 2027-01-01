import Ternary.TernCrossRepair

/-! Closure under binary addition and under weakening the marking predicate. -/
namespace Ternary.TernLabel
open Cycle Lift
set_option maxHeartbeats 11580000
set_option maxRecDepth 11586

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
theorem plus (u : Visible L X) (v : Visible L Y) : Visible L (add X Y) := by
  intro w d
  rw [IbisSettle.linear,u w d,v w d]
  rfl

theorem expand (t : ∀ b ∈ M, b ∈ L) (u : Visible M X) : Visible L X :=
  fun w d => u w fun b m => d b (t b m)

theorem dark (d : Dark L w) : read (shade L) w=false := by
  have v := TernMeasure.parity L w
  rw [TernMeasure.dark.mp d] at v
  cases c : read (shade L) w with
  | false => rfl
  | true => rw [c] at v; contradiction

end Ternary.TernLabel
