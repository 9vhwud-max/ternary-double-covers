import Ternary.SkylitInsideLinear

/-! A visible region cannot contain a whole unmarked window. -/
namespace Ternary.SkylitDark
open Cycle Lift
set_option maxHeartbeats 11700000
set_option maxRecDepth 11706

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
open SkylitSum (enclosed through)
open SkylitRegion (mass)
theorem allOne {Y : Set n} (e : enclosed Y w=true) : read Y w=true := by
  induction n with
  | zero => exact e
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | some a => exact ih e
    | none =>
      have k : enclosed (core Y) w=true := e
      have u (b : Fin 3) : read (part Y b) w=true := ih
        (SkylitSum.larger (SkylitCore.smaller Y b) k)
      change (read (part Y 0) w ^^ read (part Y 1) w ^^ read (part Y 2) w)=true
      rw [u,u,u]
      rfl

def Safe (L : List (Box n)) (X : Set n) := ∀ w, enclosed X w=true → ¬Dark L w

def Demand (L : List (Box n)) (X : Set n) (q : Nat) :=
  ∀ w, enclosed X w=true → q≤TernMeasure.count L w

theorem visible (h : Visible L X) : Safe L X := by
  intro w e t
  have k := h w t
  rw [allOne e] at k
  contradiction

end Ternary.SkylitDark
