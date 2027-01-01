import Ternary.TwinstarFaceDimension

/-! Every residual assignment pays all cuts after erasure. -/
namespace Ternary.TwinstarZone
open Cycle Lift
set_option maxHeartbeats 12160000
set_option maxRecDepth 12166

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
def Pays (L : List (Box n)) (X F : Set n) :=
  ∀ Y, Incl Y X → dim Y≤price L (off Y F)+1

theorem necessary (u : Hole L X F) : Pays L X F := by
  obtain ⟨s,⟨x,h⟩,A,p,z,t⟩ := u
  intro Y a
  have b : Total (Supported Y) (x::A.filter (off Y F)) := by
    intro G v q
    have w : Supported X G := by
      rw [←TwinstarCode.ordinary] at v ⊢
      exact TwinstarCode.mono a v
    apply (t x h).2 _ w
    intro y k
    rcases List.mem_cons.mp k with j|j
    · rw [j]; exact q _ (by simp)
    cases e : Y y with
    | false => exact v.2 y (by simp [comp,e])
    | true =>
      have d := TwinstarMissing.mem.mpr ⟨e,z y j⟩
      exact q y (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨j,d⟩))
  obtain ⟨B,f,_,c⟩ := IbisFour.basis Y
  have r := TraceField.compare (IbisSharp.linear Y) f b
  have d := TwinstarLattice.pay (TwinstarGraph.useAll p).1 (off Y F)
  rw [TwinstarGraph.paid (IbisTilt.trans (TwinstarMissing.left _ _) a)] at d
  rw [List.length_cons,c] at r
  omega

end Ternary.TwinstarZone
