import Ternary.SorrelTagsCondition

/-! Exact equivalence with a physical multiplicity cap. -/
namespace Ternary.SorrelTags
open Cycle Lift
set_option maxHeartbeats 13790000
set_option maxRecDepth 13796

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
theorem iffThin :
    Sep I w L ↔ ∀ v, ∀ x∈L, ∀ y∈L, ∀ z∈L,
      x≠y → Allows I v (w x) → Allows I v (w y) → Allows I v (w z) → z=x ∨ z=y := by
  constructor
  · exact fun h _ _ a _ b _ c => limit h a b c
  intro h x a y b z c r t u
  apply Classical.byContradiction
  intro s
  let v i := TraceCross.pick (w x i) (w y i) (w z i)
  have f : Allows I v (w x) := fun _ _ => (TraceCross.first _ _ _).1
  have g : Allows I v (w y) := fun _ _ => (TraceCross.first _ _ _).2
  have k : Allows I v (w z) := fun i l q =>
    s ⟨i,l,(TraceCross.across _ _ _).mp q⟩
  exact (h v x a y b z c r f g k).elim (Ne.symm t) (Ne.symm u)

theorem physical {p : ι → TraceLine.Pt n} (h : TraceBand.Thin p) (L : List ι) :
    Sep (List.finRange n) p L := by
  apply iffThin.mpr
  intro v x _ y _ z _ e a b c
  exact h e (fun i => a i (List.mem_finRange i))
    (fun i => b i (List.mem_finRange i)) (fun i => c i (List.mem_finRange i))

end Ternary.SorrelTags
