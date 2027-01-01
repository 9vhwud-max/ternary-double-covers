import Ternary.TwinstarKernelSuppliers

/-! The missing fields of full assignments detect every nontrivial linear check. -/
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
def Hole (L : List (Box n)) (X F : Set n) :=
  Supported X F ∧ (∃ x, F x=true) ∧ ∃ A, Every (keep L X) A ∧
    Null A F ∧ ∀ x, F x=true → Free (Supported X) (x::A) ∧ Total (Supported X) (x::A)

theorem realize (h : Critical X L) (e : LinearCheck φ) (v : Active φ X) :
    ∃ F, Hole L X F ∧ φ F=true := by
  obtain ⟨A,a,p,t⟩ := selection h e v
  obtain ⟨F,s,j,z⟩ := TwinstarTrim.cancel e v p
  refine ⟨F,⟨s,TwinstarOracle.origin e s.1 j,A,a,z,?_⟩,j⟩
  intro x b
  exact ⟨⟨⟨F,s,b,z⟩,TwinstarOracle.weaken p⟩,TwinstarCutoff.complete e t s j z b⟩

theorem span (h : Critical X L) (e : LinearCheck φ) :
    (∀ F, Hole L X F → φ F=false) ↔ ∀ F, Supported X F → φ F=false := by
  refine ⟨?_,fun r F u => r F u.1⟩
  intro z F p
  cases b : φ F with
  | false => rfl
  | true =>
    obtain ⟨G,q,r⟩ := realize h e ⟨F,p,b⟩
    rw [z G q] at r
    contradiction

end Ternary.TwinstarKernel
