import Ternary.TraceLonePrune

/-! Extension and separation for triangular witnesses. -/
namespace Ternary.TraceLone
open Cycle Lift
set_option maxHeartbeats 10360000
set_option maxRecDepth 10366

variable {α : Type} {U V : (α → Bool) → Prop} {B D : List α} {x y : α}
variable {f g : α → Bool}
open TraceList (Null Total Free Linear reduceAt)
theorem append (h : Null B f) (v : Null D f) : Null (B++D) f := by
  intro x m
  exact (List.mem_append.mp m).elim (h x) (v x)

theorem extend {A : List α} (v : Spans U B D) (m : Total U (A++D)) : Total U (A++B) := by
  intro f p q
  exact m f p (append (fun x h => q x (List.mem_append.mpr (Or.inl h)))
    (v f p (fun x h => q x (List.mem_append.mpr (Or.inr h)))))

theorem nodup (v : Free U B) : B.Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons x B ih =>
    obtain ⟨⟨f,_,j,q⟩,t⟩ := v
    refine List.nodup_cons.mpr ⟨?_,ih t⟩
    intro e
    rw [q x e] at j
    contradiction

end Ternary.TraceLone
