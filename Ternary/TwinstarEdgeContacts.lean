import Ternary.TwinstarEdgeUnit

/-! No touching occurrence is isolated at a point. -/
namespace Ternary.TwinstarEdge
open Cycle Lift
set_option maxHeartbeats 11970000
set_option maxRecDepth 11976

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
theorem noLoss (h : Critical X L) (e : X x=true) :
    keep L (off X (site x))=keep L X := by
  have a := (pin h e).2.2
  rw [IbisSum.exactPrice,IbisSum.exactPrice,
    ←TwinstarRobust.saved (TwinstarMissing.left X (site x))] at a
  rw [←TwinstarRobust.saved (TwinstarMissing.left X (site x))]
  exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp a)

theorem partner (h : Critical X L) (v : g∈keep L X) (e : X x=true) :
    ∃ y, X y=true ∧ sig g y=true ∧ y≠x := by
  rw [←noLoss h e] at v
  obtain ⟨y,a,b⟩ := IbisSum.contact.mp (List.mem_filter.mp v).2
  obtain ⟨p,q⟩ := TwinstarMissing.mem.mp a
  refine ⟨y,p,b,?_⟩
  intro t
  have z := IbisCases.atSite.mpr t
  rw [q] at z; contradiction

end Ternary.TwinstarEdge
