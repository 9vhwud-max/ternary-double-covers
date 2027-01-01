import Ternary.SorrelSeriesRadial

/-! Reading an individual ordered pair of occurrences. -/
namespace Ternary.SorrelRows
open Cycle Lift
set_option maxHeartbeats 13780000
set_option maxRecDepth 13786

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}
def pin (q t : ι×ι) : Rat := if t=q then 1 else 0

theorem good (h : e∈pairs L) : e.1∈L ∧ e.2∈L ∧ e.1≠e.2 := by
  obtain ⟨i,j⟩ := e
  obtain ⟨u,v,t⟩ := SorrelExchange.member.mp h
  exact ⟨u,v,Ne.symm t⟩

theorem flip (h : e∈pairs L) : e.swap∈pairs L := by
  obtain ⟨u,v,t⟩ := good h
  exact SorrelExchange.member.mpr ⟨v,u,t⟩

theorem read (d : L.Nodup) (h : e∈pairs L) (f : ι×ι → Rat) :
    tot (pairs L) (fun t => pin e t*f t)=f e := by
  obtain ⟨i,j⟩ := e
  obtain ⟨u,v,t⟩ := SorrelExchange.member.mp h
  rw [SorrelExchange.openPairs]
  have H (k l : ι) :
      (if l=k then 0 else pin (i,j) (k,l)*f (k,l)) =
        if k=i then (if l=j then f (k,l) else 0) else 0 := by
    unfold pin
    simp only [Prod.mk.injEq]; grind
  simp only [H]
  rw [←SorrelSum.single d u (fun k => f (k,j))]
  apply SorrelSum.same
  intro k _
  by_cases m : k=i
  · simp only [m,ite_true]
    exact SorrelSum.single d v _
  simp only [ite_eq_right m,SorrelSum.zero]

end Ternary.SorrelRows
