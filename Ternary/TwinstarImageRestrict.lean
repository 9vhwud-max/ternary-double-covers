import Ternary.TwinstarImageDelete

/-! Shortening after projection is lifting to a union. -/
namespace Ternary.TwinstarImage
open Cycle Lift
set_option maxHeartbeats 12110000
set_option maxRecDepth 12116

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
open TwinstarKernel (Hole)
theorem restrict (p : onSet V (cup Y Z) F) :
    onSet (project V Y) Z (off F Y) := by
  refine ⟨⟨F,p.1,rfl⟩,?_⟩
  intro x a
  obtain ⟨c,d⟩ := TwinstarMissing.mem.mp a
  rcases IbisOrder.test.mp (p.2 x c) with u | u
  · rw [d] at u; contradiction
  exact u

theorem lift (p : onSet (project V Y) Z F) :
    ∃ G, onSet V (cup Y Z) G ∧ off G Y=F := by
  obtain ⟨⟨G,t,rfl⟩,s⟩ := p
  refine ⟨G,⟨t,?_⟩,rfl⟩
  intro x a
  cases e : Y x with
  | true => exact IbisOrder.test.mpr (Or.inl e)
  | false => exact IbisOrder.test.mpr (Or.inr (s x (TwinstarMissing.mem.mpr ⟨a,e⟩)))

theorem within (p : Free (onSet (project V Y) Z) A) :
    Within (off Z Y) A := by
  induction A with
  | nil => intro _ e; cases e
  | cons x A ih =>
    obtain ⟨⟨F,u,v,_⟩,q⟩ := p
    intro y t
    rcases List.mem_cons.mp t with a | a
    · rw [a]
      exact TwinstarMissing.mem.mpr ⟨u.2 _ v,avoid u v⟩
    exact ih q y a

end Ternary.TwinstarImage
