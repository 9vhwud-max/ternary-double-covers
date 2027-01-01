import Ternary.SkylitPortExact

/-! A pointwise criterion for tightness without a connectivity hypothesis. -/
namespace Ternary.SkylitPort
open Cycle Lift
set_option maxHeartbeats 11830000
set_option maxRecDepth 11836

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
open SkylitSlots (marks)
open SkylitSide (budget outlay)
open SkylitBound (loss Cross)
open IbisSum (keep)
theorem iffExact (p : 0<r) :
    (Demand L X r ∧ price L X=r*dim X) ↔
    (mass X=2^n*dim X ∧ Exact L X r) := by
  constructor
  · rintro ⟨h,t⟩
    have v := SkylitMeasure.tight h t
    exact ⟨(v.resolve_right (Nat.ne_of_gt p)).2.2,sharp h t⟩
  rintro ⟨m,a⟩
  refine ⟨fun _ e => Nat.le_of_eq (every a e).symm,?_⟩
  have h : TernMeasure.count (keep L X)=(fun z => r*bit (enclosed X z)) := funext a
  have u := congrArg total h
  rw [SkylitPrice.sum,SkylitInside.scale,SkylitInside.counted,←IbisSum.exactPrice,m,
    Nat.mul_left_comm r] at u
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) u

end Ternary.SkylitPort
