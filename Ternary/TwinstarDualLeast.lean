import Ternary.TwinstarDualIntersect

/-! One observation simultaneously repairs every deficient cut. -/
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
theorem least (v : Linear V) (h : Fits V X (g::L)) (e : ¬Fits V X L) :
    ∃ Z, Short V X L Z ∧ ∀ W, Short V X L W → Incl Z W := by
  have a : ∃ Y, Short V X L Y := by
    apply Classical.byContradiction
    intro f
    exact e fun Y t => Nat.le_of_not_lt fun b => f ⟨Y,t,b⟩
  obtain ⟨Y,p⟩ := a
  obtain ⟨Z,r,m⟩ := minimal p
  refine ⟨Z,r,?_⟩
  intro W s x u
  cases b : W x with
  | true => rfl
  | false =>
    have d : less (cap Z W) Z :=
      ⟨fun _ k => (IbisTilt.inside.mp k).1,x,u,by simp [IbisTilt.cap,b]⟩
    exact False.elim (m _ d (intersect v h r s))

theorem serve (v : Linear V) (h : Fits V X (g::L)) (e : ¬Fits V X L) :
    ∃ x, sig g x=true ∧ Fits V (off X (site x)) L := by
  obtain ⟨Z,r,m⟩ := least v h e
  obtain ⟨x,a,b⟩ := IbisSum.contact.mp (TwinstarExtend.forced h r)
  refine ⟨x,b,?_⟩
  intro W u
  apply Nat.le_of_not_lt
  intro d
  have y := m W ⟨IbisTilt.trans u (TwinstarMissing.left _ _),d⟩ x a
  have q := (TwinstarMissing.mem.mp (u x y)).2
  have z := IbisCases.atSite.mpr (show x=x from rfl)
  rw [q] at z; contradiction

end Ternary.TwinstarDual
