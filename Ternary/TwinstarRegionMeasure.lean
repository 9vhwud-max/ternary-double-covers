import Ternary.TwinstarFieldRestriction

/-! Separate the readings outside the second region. -/
namespace Ternary.TwinstarRegion
open Cycle Lift
set_option maxHeartbeats 12030000
set_option maxRecDepth 12036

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
theorem outside (V : Set n → Prop) (X Y : Set n) :
    ∃ A, Within (off X Y) A ∧ Free (onSet V X) A ∧
      ∀ F, onSet V X F → Null A F → onSet V (cap X Y) F := by
  obtain ⟨A,f,u,t⟩ := TraceLone.prune (onSet V X) (points (off X Y))
  refine ⟨A,fun x e => IbisRegion.mem.mp (u x e),f,?_⟩
  intro F p a
  refine ⟨p.1,IbisTilt.both p.2 ?_⟩
  intro x b
  cases d : Y x with
  | true => rfl
  | false =>
    have c := t F p a x (IbisRegion.mem.mpr (TwinstarMissing.mem.mpr ⟨p.2 x b,d⟩))
    rw [c] at b; contradiction

theorem charge (v : Linear V)
    (t : ∀ F, onSet V X F → Null A F → onSet V (cap X Y) F) :
    deg V X≤deg V (cap X Y)+A.length := by
  obtain ⟨B,_,s,b⟩ := TwinstarCode.exactSize V (cap X Y)
  rw [←b,←List.length_append]
  apply TwinstarField.lower v
  intro F p a
  exact s F (t F p (fun x e => a x (List.mem_append.mpr (Or.inr e))))
    (fun x e => a x (List.mem_append.mpr (Or.inl e)))

end Ternary.TwinstarRegion
