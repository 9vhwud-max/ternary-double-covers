import Ternary.TraceSpanOutside

/-! The sealed nonroot keys in an exhaustive list. -/
namespace Ternary.TraceBasis
open Cycle Lift
set_option maxHeartbeats 10420000
set_option maxRecDepth 10426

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
open Classical in
noncomputable def keys (w : ι → Pt n) (r : ι) (L : List ι) :=
  L.filter (fun i => decide (Sealed w i ∧ i≠r))

theorem test : i∈keys w r L ↔ i∈L ∧ Sealed w i ∧ i≠r := by
  simp [keys]

theorem exactKeys (h : All L) : i∈keys w r L ↔ Sealed w i ∧ i≠r := by
  rw [test]
  simp only [h.has,true_and]

theorem distinct (h : L.Nodup) (w : ι → Pt n) (r : ι) :
    (keys w r L).Nodup := by
  unfold keys
  exact List.Nodup.sublist List.filter_sublist h

theorem bound (w : ι → Pt n) (r : ι) (L : List ι) : (keys w r L).length≤L.length :=
  List.length_filter_le _ _

end Ternary.TraceBasis
