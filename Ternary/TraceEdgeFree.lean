import Ternary.TraceEdgeIsolate

/-! Independence on any list of distinct binary points. -/
namespace Ternary.TraceEdge
open Cycle Lift
set_option maxHeartbeats 10390000
set_option maxRecDepth 10396

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
open TraceShell (grow grid cube)
open TraceRing (Binary inside)
theorem sub (h : B.Nodup) (b : ∀ x∈B, Binary x) : Free Even B := by
  induction B with
  | nil => exact True.intro
  | cons x B ih =>
    obtain ⟨z,e⟩ := List.nodup_cons.mp h
    refine ⟨⟨_,TraceSplit.even (hole x),TraceSplit.present (picks x),?_⟩,
      ih e (fun y u => b y (List.mem_cons_of_mem _ u))⟩
    intro y v
    apply TraceSplit.vacant
    intro t
    have m := only (b x (by simp)) (b y (List.mem_cons_of_mem _ v)) t
    rw [m] at v
    exact z v

theorem free (n : Nat) : Free Even (grid n) :=
  sub (TraceShell.distinct n) (fun _ h => inside.mp h)

end Ternary.TraceEdge
