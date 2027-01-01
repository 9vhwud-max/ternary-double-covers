import Ternary.TwinstarLabelExtension

/-! Each of the two assigned lists is separately determining. -/
namespace Ternary.TwinstarLabel
open Cycle Lift
set_option maxHeartbeats 11880000
set_option maxRecDepth 11886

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
theorem project (t : Total (Supported (cylinder X)) U) (p : Routed U A B) :
    Total (Supported X) A ∧ Total (Supported X) B := by
  constructor
  · intro F e v
    apply passes t 1 e
    intro z u
    rw [send]
    rcases p z u with ⟨a,b⟩|⟨a,_⟩
    · rw [ite_eq_right (by omega)]
      exact v _ b
    · exact ite_eq_left a
  intro F e v
  apply passes t 0 e
  intro z u
  rw [send]
  rcases p z u with ⟨a,_⟩|⟨a,b⟩
  · exact ite_eq_left a
  rw [ite_eq_right (by omega)]
  exact v _ b

end Ternary.TwinstarLabel
