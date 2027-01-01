import Ternary.TwinstarCodeSpace

/-! Measuring shortened codes by observation lists. -/
namespace Ternary.TwinstarCode
open Cycle Lift
set_option maxHeartbeats 12010000
set_option maxRecDepth 12016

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
theorem basis (V : Set n → Prop) (X : Set n) :
    ∃ A, Free (onSet V X) A ∧ Total (onSet V X) A := by
  obtain ⟨A,p,_,q⟩ := TraceLone.prune (onSet V X) (points (full n))
  exact ⟨A,p,fun F h z x => q F h z x (IbisRegion.mem.mpr rfl)⟩

noncomputable def deg (V : Set n → Prop) (X : Set n) :=
  (Classical.choose (basis V X)).length

theorem exactSize (V : Set n → Prop) (X : Set n) :
    ∃ A, Free (onSet V X) A ∧ Total (onSet V X) A ∧ A.length=deg V X :=
  ⟨_,(Classical.choose_spec (basis V X)).1,(Classical.choose_spec (basis V X)).2,rfl⟩

theorem usual (X : Set n) : deg Even X=dim X := by
  obtain ⟨A,p,q,a⟩ := exactSize Even X
  obtain ⟨B,u,v,b⟩ := IbisFour.basis X
  rw [ordinary] at p q
  exact a.symm.trans ((TraceField.same (IbisSharp.linear X) p q u v).trans b)

end Ternary.TwinstarCode
