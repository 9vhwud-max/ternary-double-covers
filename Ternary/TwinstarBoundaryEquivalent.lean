import Ternary.TwinstarBoundarySuffice

/-! Admissible holes are exactly the support sets passing every erased cut. -/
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
theorem exactTest (h : Critical X L) (s : Supported X F) (a : F x=true) :
    Hole L X F ↔ Pays L X F :=
  ⟨TwinstarZone.necessary,sufficient h s a⟩

theorem separate (h : Critical X L) (e : LinearCheck φ) (v : Active φ X) :
    ∃ F, Supported X F ∧ φ F=true ∧ Pays L X F := by
  obtain ⟨F,u,a⟩ := TwinstarKernel.realize h e v
  exact ⟨F,u.1,a,TwinstarZone.necessary u⟩

theorem obstruction (h : Critical X L) (e : LinearCheck φ) (v : Active φ X)
    (d : ∀ F, Supported X F → φ F=true →
      ∃ Y, Incl Y X ∧ price L (off Y F)+1<dim Y) : False := by
  obtain ⟨F,t,b,q⟩ := separate h e v
  obtain ⟨Y,a,c⟩ := d F t b
  exact (Nat.not_lt.mpr (q Y a)) c

end Ternary.TwinstarBoundary
