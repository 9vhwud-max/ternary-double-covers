import Ternary.TwinstarZoneFinance

/-! The erased inequalities recover one full assignment outside the field. -/
namespace Ternary.TwinstarBoundary
open Cycle Lift
set_option maxHeartbeats 12170000
set_option maxRecDepth 12176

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
open TwinstarImage (project)
open TwinstarPairing (Price)
open TwinstarZone (Pays)
theorem complete (s : Supported X F) (a : F x=true)
    (p : Free (onSet (project Even F) X) A)
    (t : Total (onSet (project Even F) X) A) :
    Free (Supported X) (x::A) ∧ Total (Supported X) (x::A) := by
  have e : onSet Even (cup F X)=Supported X := by
    rw [IbisTilt.absorb (TwinstarFace.inside s),TwinstarCode.ordinary]
  have f := TwinstarSplit.independent p (TwinstarFace.reference s.1 a)
  have k := TwinstarSplit.total t (TwinstarFace.unique s.1 a)
  rw [e] at f k
  exact ⟨f,k⟩

theorem sufficient (h : Critical X L) (s : Supported X F) (a : F x=true)
    (q : Pays L X F) : Hole L X F := by
  have v := TwinstarZone.finance s a q
  obtain ⟨A,p,f,t,w,d⟩ := TwinstarMerge.choose (TraceCode.linear n) v
  rw [IbisTilt.absorb (TwinstarFace.inside s),TwinstarCode.usual,TwinstarCode.usual,
    TwinstarFace.single s.1 a,TwinstarEdge.size h,IbisSum.exactPrice] at d
  refine ⟨s,⟨x,a⟩,A,TwinstarGraph.all p (by omega),?_,fun _ b => complete s b f t⟩
  exact fun _ e => (TwinstarMissing.mem.mp (w _ e)).2

end Ternary.TwinstarBoundary
