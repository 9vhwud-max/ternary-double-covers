import Ternary.SkylitRegionLower

/-! A pointwise description of the points of each window. -/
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
def enclosed : {n : Nat} → Set n → Win n → Bool
  | 0,X,_ => X IbisWide.origin
  | _+1,P,w => match w.1 with
    | some a => enclosed (part P a) w.2
    | none => enclosed (core P) w.2

def through : {n : Nat} → Win n → Set n
  | 0,_ => full 0
  | _+1,w => fun x => through w.2 (IbisCarry.rest x) &&
    match w.1 with
    | none => true
    | some a => decide (x 0=a)

theorem fixed (a : Fin 3) (w : Win n) (b : Fin 3) (x : Pt n) :
    through (n:=n+1) (some a,w) (grow b x)=true ↔ through w x=true ∧ b=a := by
  simp [through]
  intro _
  exact decide_eq_true_iff

theorem free (w : Win n) (a : Fin 3) (x : Pt n) :
    through (n:=n+1) (none,w) (grow a x)=through w x := by
  simp [through]

end Ternary.SkylitSum
