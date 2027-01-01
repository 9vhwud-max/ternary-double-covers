import Ternary.SkylitSumCube

/-! The recursive test means that every point of the window lies in the region. -/
namespace Ternary.SkylitSum
open Cycle Lift
set_option maxHeartbeats 11680000
set_option maxRecDepth 11686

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
open SkylitCore (core)
theorem inside (X : Set n) (w : Win n) : enclosed X w=true ↔ Incl (through w) X := by
  induction n with
  | zero =>
    constructor
    · intro t x _
      have e : x=IbisWide.origin := by funext i; exact Fin.elim0 i
      rw [e]
      exact t
    exact fun t => t _ rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | some a =>
      change enclosed (part X a) w=true ↔ _
      rw [ih]
      constructor
      · intro t x e
        rw [←TraceShell.parts x] at e ⊢
        obtain ⟨p,b⟩ := (fixed a w _ _).mp e
        rw [b]
        exact t _ p
      exact fun t x p => t (grow a x) ((fixed a w a x).mpr ⟨p,rfl⟩)
    | none =>
      change enclosed (core X) w=true ↔ _
      rw [ih]
      constructor
      · intro t x e
        rw [←TraceShell.parts x] at e ⊢
        rw [free] at e
        exact SkylitCore.member.mp (t _ e) _
      exact fun t x p => SkylitCore.member.mpr fun a => t (grow a x) (by rw [free]; exact p)

theorem larger (p : Incl X Y) (e : enclosed X w=true) : enclosed Y w=true :=
  (inside _ _).mpr (IbisTilt.trans ((inside _ _).mp e) p)

end Ternary.SkylitSum
