import Ternary.IbisMixtureBudget

/-! Read all but the overhead dimension from the remaining occurrences. -/
namespace Ternary.IbisMixture
open Cycle Lift
set_option maxHeartbeats 11170000
set_option maxRecDepth 11176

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
theorem supplement (h : Incl X (shade (L++M))) :
    ∃ A, Picks L A ∧ 2^n≤rank (cup (comp X) (scope A))+weight M/2^n := by
  obtain ⟨A,p,v⟩ := IbisCases.sufficient (residual h)
  exact ⟨A,p,by omega⟩

theorem ceiling (M : List (Box n)) : weight M/2^n≤M.length := by
  have p : weight M≤M.length*2^n := IbisWhole.total M
  have q : 0<2^n := Nat.pow_pos (by decide)
  have t := Nat.div_mul_le_self (weight M) (2^n)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans t p) q

theorem saving (M : List (Box n)) (x : TraceLine.Pt n)
    (u : 1<tally M (TracePoint.point x)) : weight M/2^n<M.length := by
  have h : weight M≤M.length*2^n := IbisWhole.total M
  have t : weight M≠M.length*2^n := by
    intro e
    have a := IbisPartition.markCount (w:=IbisPartition.pin x) e
    rw [IbisPartition.value] at a
    split at a <;> omega
  exact (Nat.div_lt_iff_lt_mul (show 0<2^n from Nat.pow_pos (by decide))).mpr
    (Nat.lt_of_le_of_ne h t)

end Ternary.IbisMixture
