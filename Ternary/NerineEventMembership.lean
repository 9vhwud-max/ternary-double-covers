import Ternary.NerineEventRead

/-! Keep exactly the rows passing all selected tests. -/
namespace Ternary.NerineEvent
open Cycle Lift
set_option maxHeartbeats 20850000
set_option maxRecDepth 20856

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
theorem mem : x ∈ keep X P ↔ x ∈ X ∧ ∀ p ∈ P, p x = true := by
  induction P generalizing X with
  | nil => simp [keep]
  | cons p P ih =>
    rw [step,ih,List.mem_filter]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨h,v⟩,r⟩
      refine ⟨h,?_⟩
      intro q hq
      rcases hq with e | e
      · exact e ▸ v
      exact r _ e
    · rintro ⟨h,v⟩
      exact ⟨⟨h,v p (Or.inl rfl)⟩,fun q hq => v q (Or.inr hq)⟩

end Ternary.NerineEvent
