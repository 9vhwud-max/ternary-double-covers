import Ternary.SorrelCountLabels

/-! Occurrences giving full pair boxes on a face are separated. -/
namespace Ternary.SorrelCount
open Cycle Lift
set_option maxHeartbeats 14780000
set_option maxRecDepth 14786

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
theorem separated (h : Double A) (x : Face n) :
    Sep (List.range (count x)) (fun i => omitAt x (A.get i)) (onFace x A) := by
  apply SorrelTags.iffThin.mpr
  intro v i p j q k r d l t u
  let J := List.finRange A.length
  have z : Double (J.map A.get++[]) := by rw [List.append_nil,indexed]; exact h
  have mem {e : Fin A.length} (a : e∈onFace x A)
      (s : Allows (List.range (count x)) v (omitAt x (A.get e))) :
      e∈SorrelTriple.owners J A.get (put x v) := by
    have b := List.mem_filter.mp a
    exact List.mem_filter.mpr ⟨b.1,decide_eq_true (SorrelError.force _ _ _ b.2 s)⟩
  exact SorrelTriple.few (SorrelTriple.depth (B:=A.get) z (put x v))
    (mem p l) (mem q t) (mem r u) d

end Ternary.SorrelCount
