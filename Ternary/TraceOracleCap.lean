import Ternary.TracePlaneCount

/-! Two selected owners per point at most. -/
namespace Ternary.TraceOracle
open Cycle Lift
set_option maxHeartbeats 10710000
set_option maxRecDepth 10716

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceCount (sealedList correction)
open TraceSlot (owners)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {Y Z : List (Pt n)}
open TracePlane (row cost)
theorem cap (d : Thin w) (t : L.Nodup) (x : Pt n) :
    (owners w L x).length≤2 := by
  have distinct : (owners w L x).Nodup := List.Nodup.sublist List.filter_sublist t
  have gs (i) (q : i∈owners w L x) : Hit (w i) x := by
    simp [owners] at q
    exact q.2
  generalize owners w L x=U at *
  match U with
  | [] => simp
  | [_] => simp
  | [_,_] => simp
  | i::j::k::T =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
    have v := d distinct.1.1 (gs i (by simp)) (gs j (by simp)) (gs k (by simp))
    exact False.elim (v.elim (Ne.symm distinct.1.2.1) (Ne.symm distinct.2.1.1))

theorem nodup (h : All L) (w : ι → Pt n) : (sealedList w L).Nodup :=
  List.Nodup.sublist List.filter_sublist h.unique

end Ternary.TraceOracle
