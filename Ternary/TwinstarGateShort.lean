import Ternary.TwinstarGatePaid

/-! A failed robust transversal requires a subregion with insufficient payment. -/
namespace Ternary.TwinstarGate
open Cycle Lift
set_option maxHeartbeats 11940000
set_option maxRecDepth 11946

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open TwinstarLayer (cylinder drop)
open TwinstarRaise (raiseBox raise)
open TwinstarPair (TwinTest)
open TwinstarTest (Routed)
open TwinstarPart (Twin)
open TwinstarLift (Reserve Stable)
theorem enough (h : Paired L) (e : Paid L X r) : Stable X L r :=
  TwinstarLift.stable (funded h e)

theorem obstruction (h : Paired L) (v : ¬Stable X L r) :
    ∃ Y, Incl Y X ∧ 0<dim Y ∧ price L Y<2*dim Y+r ∧
      SkylitBound.loss L Y+2^n≤2*SkylitDark.debt L Y+2^n*r := by
  apply Classical.byContradiction
  intro d
  apply v
  apply TwinstarLift.stable
  intro Y t u
  have e := SkylitMeasure.slack h Y
  by_cases a : price L Y<2*dim Y+r
  · have b := Nat.mul_le_mul_left (2^n) (show price L Y+1≤2*dim Y+r from a)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at b
    exact False.elim (d ⟨Y,t,u,a,by omega⟩)
  omega

end Ternary.TwinstarGate
