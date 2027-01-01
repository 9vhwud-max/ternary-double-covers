import Ternary.TwinstarCutoffPay

/-! A hyperplane basis uses every supplier without exception. -/
namespace Ternary.TwinstarKernel
open Cycle Lift
set_option maxHeartbeats 12100000
set_option maxRecDepth 12106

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
theorem selection (h : Critical X L) (e : LinearCheck φ) (v : Active φ X) :
    ∃ A, Every (keep L X) A ∧ Free (onSet (kernel φ) X) A ∧
      Total (onSet (kernel φ) X) A := by
  obtain ⟨B,p,t⟩ := TwinstarLattice.supply (TwinstarOracle.closed e) (TwinstarCutoff.fits h e v)
  obtain ⟨A,a,f,z⟩ := IbisSharp.prune p (onSet (kernel φ) X)
  have u : Total (onSet (kernel φ) X) A := fun F r q => t F r (z F r q)
  refine ⟨A,TwinstarGraph.all a ?_,f,u⟩
  have c := TwinstarField.lower (TwinstarOracle.closed e) u
  have g := TwinstarCutoff.number e v
  have k := TwinstarEdge.size h
  rw [IbisSum.exactPrice] at k
  have j := IbisPoint.count a
  omega

end Ternary.TwinstarKernel
