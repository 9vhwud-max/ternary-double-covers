import Ternary.TwinstarLatticeTest

/-! Linear questions on the entire space of line-even fields. -/
namespace Ternary.TwinstarOracle
open Cycle Lift
set_option maxHeartbeats 12070000
set_option maxRecDepth 12076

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
def LinearCheck (φ : Set n → Bool) :=
  ∀ F G, Even F → Even G → φ (fun x => F x ^^ G x)=(φ F ^^ φ G)

def Active (φ : Set n → Bool) (X : Set n) :=
  ∃ F, Supported X F ∧ φ F=true

def kernel (φ : Set n → Bool) (F : Set n) := Even F ∧ φ F=false

theorem closed (e : LinearCheck φ) : Linear (kernel φ) := by
  rintro F G ⟨f,a⟩ ⟨g,b⟩
  exact ⟨TraceCode.linear n f g,by rw [e F G f g,a,b]; rfl⟩

theorem restricted :
    onSet (kernel φ) X F ↔ Supported X F ∧ φ F=false := by
  rw [←TwinstarCode.ordinary]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Ternary.TwinstarOracle
