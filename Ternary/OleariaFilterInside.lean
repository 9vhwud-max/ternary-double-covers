import Ternary.NerineSignalAll

/-! Retaining more tests can only shrink the joint intersection. -/
namespace Ternary.OleariaFilter
open Cycle Lift
set_option maxHeartbeats 21240000
set_option maxRecDepth 21246

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget

theorem shrink (e : P ⊆ Q) : keep X Q ⊆ keep X P := by
  intro x h
  obtain ⟨a,b⟩ := mem.mp h
  exact mem.mpr ⟨a,fun p u => b p (e u)⟩

end Ternary.OleariaFilter
