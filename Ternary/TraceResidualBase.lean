import Ternary.TraceDropCount

/-! A full exterior sample starts the contraction. -/
namespace Ternary.TraceResidual
open Cycle Lift
set_option maxHeartbeats 10680000
set_option maxRecDepth 10686

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceDefect (value)
open TraceLabel (Allowed)
open TraceBasis (site)
variable {u : ι → Bool} {Y Z : List (Pt n)}
open TraceGraph (Reach Flat)
open TracePathway (Space mark)
open TraceReach (Forest Fresh)
open TraceForest (Sample Resolves)
open TraceRooted (Basis)
open TraceClass (Sparse Chart)
open TraceJoint (Joins)
open TraceGrowth (Spanning)
open TraceCount (sealedList correction)
theorem base (w : ι → Pt n) :
    ∃ D, Basis w [] D ∧ Outside w D ∧ Reads w D := by
  obtain ⟨D,f,s,t⟩ := TraceSpan.prune w
  exact ⟨D,⟨fun x m => Or.inl (s x m),f,fun p q v =>
    ⟨t p q v,fun _ u => by simp at u⟩⟩,s,t⟩

theorem price (d : Thin w) (h : All L) (q : Forest w [] B) :
    B.length+correction w L≤(sealedList w L).length := by
  obtain ⟨D,a,s,t⟩ := base w
  have v := TraceSpace.balance d h s a.2.1 t
  have r := TraceSpan.small (TraceRooted.freshStep d h a q).2.1
  rw [List.length_append] at r
  omega

theorem sufficient (d : Thin w) (h : All L) (v : Joins w Y) (t : Resolves w Y D) :
    Total Even D := by
  intro f p u
  have z := t f p u
  exact (TraceJoint.full d h).mp v f p (TraceLone.append
    (fun _ a => TraceFace.zero z.1 (TraceSpan.which.mp a)) z.2)

end Ternary.TraceResidual
