import Ternary.NemesiaColumnProfile

/-! A positive side size always provides an accepted trit. -/
namespace Ternary.NemesiaColumn
open Cycle Lift
set_option maxHeartbeats 20430000
set_option maxRecDepth 20436

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}

theorem find {q : Col α} {z : α} (h : 0<arity q z) :
    ∃ t, q t z=true := by
  unfold arity at h
  by_cases a : q 0 z=true
  · exact ⟨0,a⟩
  by_cases b : q 1 z=true
  · exact ⟨1,b⟩
  exact ⟨2,by cases h' : q 2 z <;> simp_all⟩

end Ternary.NemesiaColumn
