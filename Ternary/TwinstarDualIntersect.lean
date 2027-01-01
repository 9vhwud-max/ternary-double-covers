import Ternary.TwinstarExtendFee

/-! Bad tail cuts are closed under intersection. -/
namespace Ternary.TwinstarDual
open Cycle Lift
set_option maxHeartbeats 12050000
set_option maxRecDepth 12056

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
theorem intersect (v : Linear V) (h : Fits V X (g::L))
    (u : Short V X L Y) (t : Short V X L Z) : Short V X L (cap Y Z) := by
  have a : Incl (cap Y Z) X := fun y p => u.1 y (IbisTilt.inside.mp p).1
  have b := TwinstarExtend.capOne h (IbisTilt.join u.1 t.1)
  have c := TwinstarExtend.sub L Y Z
  have e := TwinstarRegion.super (V:=V) v Y Z
  have d := u.2
  have f := t.2
  exact ⟨a,by omega⟩

theorem minimal {Y : Set n} (p : Short V X L Y) :
    ∃ Z, Short V X L Z ∧ ∀ W, less W Z → ¬Short V X L W := by
  by_cases h : ∀ W, less W Y → ¬Short V X L W
  · exact ⟨Y,p,h⟩
  have b : ∃ W, less W Y ∧ Short V X L W := by
    apply Classical.byContradiction
    intro f
    exact h fun W u t => f ⟨W,u,t⟩
  obtain ⟨W,a,c⟩ := b
  exact minimal (Y:=W) c
termination_by (points Y).length
decreasing_by exact TwinstarMissing.smaller a

end Ternary.TwinstarDual
