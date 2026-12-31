import Ternary.TraceDefectSum

/-! Empty and single contributions to a binary sum. -/
namespace Ternary.TraceDefect
open Cycle Lift
set_option maxHeartbeats 10270000
set_option maxRecDepth 10276

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
open TraceSplit (cell)
theorem zero (m : ∀ k∈L, ¬Hit (w k) x) : value w u L x=false := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [value,TraceSplit.vacant (m i (by simp)),
      ih (fun k e => m k (List.mem_cons_of_mem _ e))]
    simp

theorem one (h : L.Nodup) (m : i∈L) (b : Hit (w i) x)
    (z : ∀ k∈L, Hit (w k) x → k=i) (u : ι → Bool) :
    value w u L x=u i := by
  induction L with
  | nil => simp at m
  | cons j L ih =>
    obtain ⟨t,e⟩ := List.nodup_cons.mp h
    have r (k) (q : k∈L) := z k (List.mem_cons_of_mem _ q)
    rcases List.mem_cons.mp m with a|a
    · subst j
      have v : ∀ k∈L, ¬Hit (w k) x := by
        intro k q v; exact t ((r k q v) ▸ q)
      rw [value,TraceSplit.present b,zero v]
      simp
    have v : ¬Hit (w j) x := fun k => t ((z j (by simp) k).symm ▸ a)
    rw [value,TraceSplit.vacant v,ih e a r]
    simp

end Ternary.TraceDefect
