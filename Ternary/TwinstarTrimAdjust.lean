import Ternary.TwinstarOraclePoint

/-! Cancel the readings in a kernel basis while retaining a positive bit. -/
namespace Ternary.TwinstarTrim
open Cycle Lift
set_option maxHeartbeats 12080000
set_option maxRecDepth 12086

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
open TwinstarExtend (Fits Short)
variable {φ : Set n → Bool}
open TwinstarOracle (LinearCheck Active kernel)
theorem cancel (e : LinearCheck φ) (v : Active φ X)
    (p : Free (onSet (kernel φ) X) A) :
    ∃ F, Supported X F ∧ φ F=true ∧ Null A F := by
  induction A with
  | nil =>
    obtain ⟨F,s,t⟩ := v
    exact ⟨F,s,t,by intro _ h; cases h⟩
  | cons x A ih =>
    obtain ⟨⟨G,u,r,m⟩,q⟩ := p
    obtain ⟨F,s,t,b⟩ := ih q
    obtain ⟨g,a⟩ := TwinstarOracle.restricted.mp u
    cases j : F x with
    | false =>
      refine ⟨F,s,t,?_⟩
      intro y l
      rcases List.mem_cons.mp l with h|h
      · rw [h,j]
      exact b y h
    | true =>
      refine ⟨fun y => F y ^^ G y,IbisSharp.linear X s g,?_,?_⟩
      · rw [e F G s.1 g.1,t,a]; rfl
      intro y l
      change (F y ^^ G y)=false
      rcases List.mem_cons.mp l with h|h
      · rw [h,j,r]; rfl
      rw [b y h,m y h]; rfl

end Ternary.TwinstarTrim
