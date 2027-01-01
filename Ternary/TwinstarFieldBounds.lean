import Ternary.TwinstarCodeDimension

/-! Two-sided comparison with shortened dimension. -/
namespace Ternary.TwinstarField
open Cycle Lift
set_option maxHeartbeats 12020000
set_option maxRecDepth 12026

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
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
open TwinstarRobust (localRank lost)
open TwinstarGraph (Every Rooted)
open TraceList (Linear)
variable {V J : Set n → Prop} {F G : Set n}
open TwinstarCode (deg onSet)
theorem enlarge (t : ∀ F, V F → J F) (q : Free V A) : Free J A := by
  induction A with
  | nil => exact True.intro
  | cons x A ih =>
    obtain ⟨⟨F,p,v,u⟩,e⟩ := q
    exact ⟨⟨F,t F p,v,u⟩,ih e⟩

theorem upper (v : Linear V) (p : Free (onSet V X) A) : A.length≤deg V X := by
  obtain ⟨B,_,t,d⟩ := TwinstarCode.exactSize V X
  rw [←d]
  exact TraceField.compare (TwinstarCode.linear v X) p t

theorem lower (v : Linear V) (t : Total (onSet V X) A) : deg V X≤A.length := by
  obtain ⟨B,p,_,d⟩ := TwinstarCode.exactSize V X
  rw [←d]
  exact TraceField.compare (TwinstarCode.linear v X) p t

end Ternary.TwinstarField
