import Ternary.SkylitAnchorUnit

/-! Strict loss at any omitted point of a touched box. -/
namespace Ternary.SkylitAnchor
open Cycle Lift
set_option maxHeartbeats 11730000
set_option maxRecDepth 11736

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
open SkylitPoint (volume)
open SkylitMass (share unit fee pick)
theorem bound (g : Box n) (X : Set n) : share g X≤2^n := by
  have t := pieces g X
  omega

theorem nonzero (a : X x=true) (h : sig g x=true) : 0<share g X :=
  Nat.mul_pos (SkylitMass.positive _) (SkylitPoint.nonzero (IbisTilt.inside.mpr ⟨a,h⟩))

theorem strict (a : X x=false) (h : sig g x=true) : share g X<2^n := by
  have t := pieces g X
  have u := nonzero (X:=comp X) (by simp [comp,a]) h
  omega

theorem zero (t : IbisSum.meets X g=false) : share g X=0 := by
  have e : cap X (sig g)=IbisPrice.nil n := by
    funext x
    cases a : cap X (sig g) x with
    | false => rfl
    | true =>
      obtain ⟨p,q⟩ := IbisTilt.inside.mp a
      have m := IbisSum.contact.mpr ⟨x,p,q⟩
      rw [t] at m
      contradiction
  rw [share,e,SkylitPoint.void,Nat.mul_zero]

end Ternary.SkylitAnchor
