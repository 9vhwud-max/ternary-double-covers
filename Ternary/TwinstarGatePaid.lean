import Ternary.TwinstarCutEquivalence

/-! A quantitative comparison between dark windows and lost exterior shares. -/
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
def Paid (L : List (Box n)) (X : Set n) (r : Nat) :=
  ∀ Y, Incl Y X → 0<dim Y →
    2*SkylitDark.debt L Y+2^n*r<SkylitBound.loss L Y+2^n

theorem funded (h : Paired L) (e : Paid L X r) : Reserve X L r := by
  intro Y p t
  have m := e Y p t
  have a := SkylitMeasure.slack h Y
  have b : 2^n*(2*dim Y+r)<2^n*(price L Y+1) := by
    rw [Nat.mul_add,Nat.mul_add (2^n) (price L Y),Nat.mul_one]
    omega
  have k := Nat.lt_of_mul_lt_mul_left b
  omega

end Ternary.TwinstarGate
