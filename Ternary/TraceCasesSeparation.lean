import Ternary.TraceWeightsTotal

/-! A single sealed box avoids all other sites and the entire exterior. -/
namespace Ternary.TraceCases
open Cycle Lift
set_option maxHeartbeats 10440000
set_option maxRecDepth 10446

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
open TraceBasis (site keys)
theorem separates (d : Thin w) (s : Sealed w i) (q : i≠r)
    (a : i∉C) (v : ∀ j∈C, j≠r) (b : Outside w D) :
    Null (C.map (site w r)++D) (TraceSplit.cell (w i)) := by
  intro x u
  apply TraceSplit.vacant
  rcases List.mem_append.mp u with z|z
  · obtain ⟨j,m,rfl⟩ := List.mem_map.mp z
    exact TraceBasis.noThird d (v j m) q (fun e => a (e.symm ▸ m))
  exact fun k => b x z (s x k)

theorem extend (d : Thin w) (c : C.Nodup) (v : ∀ i∈C, Sealed w i ∧ i≠r)
    (b : Outside w D) (f : Free Even D) : Free Even (C.map (site w r)++D) := by
  induction C with
  | nil => exact f
  | cons i C ih =>
    obtain ⟨a,z⟩ := List.nodup_cons.mp c
    obtain ⟨s,q⟩ := v i (by simp)
    have g (j) (m : j∈C) := v j (List.mem_cons_of_mem _ m)
    exact ⟨⟨_,TraceSplit.even (w i),TraceSplit.present (TraceBasis.own w r i),
      separates d s q a (fun j m => (g j m).2) b⟩,ih z g⟩

end Ternary.TraceCases
