import Ternary.SkylitPointCount

/-! Support positivity and splitting a point count by any region. -/
namespace Ternary.SkylitPoint
open Cycle Lift
set_option maxHeartbeats 11710000
set_option maxRecDepth 11716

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
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
theorem base (X : Set 0) : volume X=bit (X IbisWide.origin) := rfl

theorem nonzero (v : X x=true) : 0<volume X := by
  induction n with
  | zero =>
    have e : x=IbisWide.origin := by funext i; exact Fin.elim0 i
    rw [base,←e,v]; exact Nat.zero_lt_succ _
  | succ n ih =>
    have e : part X (x 0) (fun i => x i.succ)=true := by
      rw [part,TraceShell.parts]; exact v
    have u := ih e
    rw [branches]
    rcases (show ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 by decide) (x 0) with t|t|t <;>
      rw [t] at u <;> omega

theorem split (X Y : Set n) :
    volume (cap X Y)+volume (cap (comp X) Y)=volume Y := by
  unfold volume
  induction TraceShell.cube n with
  | nil => rfl
  | cons z L ih =>
    have h : bit (cap X Y z)+bit (cap (comp X) Y z)=bit (Y z) := by
      unfold cap comp
      cases X z <;> cases Y z <;> rfl
    simp only [List.map_cons,List.sum_cons]
    omega

end Ternary.SkylitPoint
