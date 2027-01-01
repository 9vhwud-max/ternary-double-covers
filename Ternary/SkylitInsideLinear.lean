import Ternary.SkylitInsideLists

/-! Monotonicity and linearity on the common list of windows. -/
namespace Ternary.SkylitInside
open Cycle Lift
set_option maxHeartbeats 11690000
set_option maxRecDepth 11696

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
theorem add (f g : Win n → Nat) :
    total (fun w => f w+g w)=total f+total g := by
  unfold total
  induction windows n with
  | nil => rfl
  | cons w L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem scale (r : Nat) (f : Win n → Nat) :
    total (fun w => r*f w)=r*total f := by
  unfold total
  induction windows n with
  | nil => simp
  | cons w L ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem mono {f g : Win n → Nat} (h : ∀ w, f w≤g w) : total f≤total g := by
  unfold total
  induction windows n with
  | nil => exact Nat.le_refl _
  | cons w L ih => exact Nat.add_le_add (h w) ih

theorem zero (n : Nat) : total (fun _ : Win n => 0)=0 := by
  simpa using scale 0 (fun _ : Win n => 0)

end Ternary.SkylitInside
