import Ternary.TwinstarCutFailure

/-! The exact extremal enclosed-window configuration is also sufficient for failure. -/
namespace Ternary.TwinstarCut
open Cycle Lift
set_option maxHeartbeats 11930000
set_option maxRecDepth 11936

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
theorem rigid (h : Paired L) (s : Safe L X) :
    (¬Stable X L 1) ↔ ∃ Y, Incl Y X ∧ 0<dim Y ∧
      SkylitRegion.mass Y=2^n*dim Y ∧ SkylitPort.Exact L Y 2 := by
  constructor
  · intro v
    obtain ⟨Y,p,t,_,u⟩ := forced h s v
    exact ⟨Y,p,t,u⟩
  rintro ⟨Y,p,t,b,e⟩ u
  have j := ((SkylitPort.iffExact (by decide : 0<2)).mpr ⟨b,e⟩).2
  have a := TwinstarLift.criterion.mpr u Y p t
  omega

end Ternary.TwinstarCut
