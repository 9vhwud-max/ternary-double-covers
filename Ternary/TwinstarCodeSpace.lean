import Ternary.TwinstarSpreadTest

/-! Shortening an arbitrary binary code on a point region. -/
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
def onSet (V : Set n → Prop) (X : Set n) (F : Set n) := V F ∧ Incl F X

theorem linear (v : Linear V) (X : Set n) : Linear (onSet V X) := by
  rintro F G ⟨a,s⟩ ⟨b,t⟩
  refine ⟨v a b,?_⟩
  intro x e
  cases f : F x with
  | true => exact s x f
  | false =>
    cases g : G x with
    | true => exact t x g
    | false => simp [f,g] at e

theorem mono (a : Incl X Y) (f : onSet V X F) : onSet V Y F :=
  ⟨f.1,IbisTilt.trans f.2 a⟩

theorem ordinary (X : Set n) : onSet Even X=Supported X := by
  funext F
  apply propext
  constructor
  · rintro ⟨h,t⟩
    refine ⟨h,?_⟩
    intro x p
    cases e : F x with
    | false => rfl
    | true => simp [comp,t x e] at p
  rintro ⟨h,t⟩
  refine ⟨h,?_⟩
  intro x p
  cases e : X x with
  | true => rfl
  | false =>
    have q := t x (by simp [comp,e])
    rw [q] at p; contradiction

end Ternary.TwinstarCode
