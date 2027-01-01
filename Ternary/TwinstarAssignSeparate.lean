import Ternary.TwinstarAssignPreserve

/-! Every root can be separated simultaneously from one contact of each supplier. -/
namespace Ternary.TwinstarAssign
open Cycle Lift
set_option maxHeartbeats 12200000
set_option maxRecDepth 12206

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
theorem split (h : Critical X L) (a : X x=true) :
    ∃ F, Hole L X F ∧ F x=true ∧
      ∀ g∈keep L X, ∃ y, X y=true ∧ sig g y=true ∧ F y=false := by
  obtain ⟨F,p,v⟩ := accessible h a
  refine ⟨F,p,v,?_⟩
  intro g t
  rw [←survives h p] at t
  obtain ⟨y,b,c⟩ := IbisSum.contact.mp (List.mem_filter.mp t).2
  obtain ⟨s,u⟩ := TwinstarMissing.mem.mp b
  exact ⟨y,s,c,u⟩

theorem distinguish (h : Critical X L) (s : Supported X G) (d : G x≠G y) :
    ∃ F, Hole L X F ∧ F x≠F y := by
  let ψ : Set n → Bool := fun f => f x ^^ f y
  have j : LinearCheck ψ := by
    intro A B _ _
    change (A x ^^ B x ^^ (A y ^^ B y))=(A x ^^ A y ^^ (B x ^^ B y))
    exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d))=(a ^^ c ^^ (b ^^ d))) _ _ _ _
  have t : ψ G=true := by
    unfold ψ
    exact (by decide : ∀ u v : Bool, u≠v → (u ^^ v)=true) _ _ d
  obtain ⟨F,p,e⟩ := TwinstarKernel.realize h j ⟨G,s,t⟩
  refine ⟨F,p,?_⟩
  intro a
  simp [ψ,a] at e

end Ternary.TwinstarAssign
