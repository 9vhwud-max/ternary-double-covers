import Ternary.IbisGoalUnique

/-! A necessary and sufficient support criterion for any exact double cover. -/
namespace Ternary.IbisGoal
open Cycle Lift
set_option maxHeartbeats 11220000
set_option maxRecDepth 11226

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
open IbisCriterion (Gate Bad)
open IbisCases (site scope Picks)
open IbisPoint (price Test Selection)
open IbisSum (meets keep)
open IbisContract (weight)
open TracePoint (pair point)
variable {R Q D : List (Box n)}
open IbisTotal (Inevitable)
open IbisLevel (Reserve)
def twice (M : List (Box n)) : Set n :=
  fun x => decide (tally M (point x)=2)

theorem outside (g : Double L) (p : L.Perm (M++Q)) :
    price Q (twice M)=0 := by
  suffices v : ∀ x, twice M x=true → tally Q (point x)=0 by
    unfold price fee
    clear p
    induction Q with
    | nil => rfl
    | cons b Q ih =>
      have u (x) (e : twice M x=true) : hit b (point x)+tally Q (point x)=0 := v x e
      have w : Incl (sig b) (comp (twice M)) := by
        intro x j
        have a := IbisBound.test.mp j
        cases e : twice M x with
        | false => simp [comp,e]
        | true => have m := u x e; omega
      rw [List.map_cons,List.sum_cons,IbisMasks.waived w,Nat.zero_add]
      exact ih fun x t => by have k := u x t; omega
  intro x h
  have a := TraceStar.transfer g p (point x)
  have z := of_decide_eq_true h
  simp only [tally,List.map_append,List.sum_append] at z a ⊢
  omega

theorem certify (g : Double L) :
    (∃ B, Selection (full n) L B) ↔
    ∀ M Q, L.Perm (M++Q) → dim (twice M)≤M.length := by
  rw [←IbisPoint.basis]
  constructor
  · intro t M Q p
    have a := t (twice M) fun _ _ => rfl
    rw [IbisContract.contact p,outside g p,Nat.add_zero] at a
    exact Nat.le_trans a (IbisMasks.limited _ _)
  intro v H _
  obtain ⟨Q,p⟩ := IbisBalance.split L H
  have u : Incl H (twice (keep L H)) := by
    intro x e
    exact decide_eq_true ((IbisSum.tallyEq L e).trans (g _))
  rw [IbisSum.exactPrice]
  exact Nat.le_trans (IbisTilt.dimMono u) (v _ _ p)

theorem sufficient (g : Double L)
    (v : ∀ M Q, L.Perm (M++Q) → dim (twice M)≤M.length) : 2^n≤L.length := by
  obtain ⟨A,p⟩ := (certify g).mpr v
  rw [←IbisPoint.unconditioned]
  exact IbisPoint.size p

end Ternary.IbisGoal
