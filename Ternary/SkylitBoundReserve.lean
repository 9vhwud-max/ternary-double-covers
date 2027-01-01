import Ternary.SkylitScaleResidual

/-! An exact boundary loss from the portions outside the measured region. -/
namespace Ternary.SkylitBound
open Cycle Lift
set_option maxHeartbeats 11780000
set_option maxRecDepth 11786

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
def margin (g : Box n) (X : Set n) :=
  if IbisSum.meets X g then share g (comp X) else 0

def loss (L : List (Box n)) (X : Set n) := (L.map fun g => margin g X).sum

theorem balance (L : List (Box n)) (X : Set n) :
    budget L X+loss L X=2^n*price L X := by
  rw [IbisSum.exactPrice]
  unfold budget loss IbisSum.keep
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.filter_cons]
    cases e : IbisSum.meets X b with
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,margin,e,
        SkylitAnchor.zero e,Nat.zero_add]
      exact ih
    | true =>
      have a := SkylitAnchor.pieces b X
      unfold margin at ih
      simp only [ite_true,List.length_cons,List.map_cons,List.sum_cons,margin,e,Nat.mul_add,Nat.mul_one]
      omega

end Ternary.SkylitBound
