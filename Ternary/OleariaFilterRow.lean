import Ternary.OleariaFilterInside

/-! The same monotonicity holds when deleting sample rows. -/
namespace Ternary.OleariaFilter
open Cycle Lift
set_option maxHeartbeats 21240000
set_option maxRecDepth 21246

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget

theorem rows (e : X ⊆ Y) : keep X P ⊆ keep Y P := by
  intro x h
  obtain ⟨a,b⟩ := mem.mp h
  exact mem.mpr ⟨e a,b⟩

theorem filter_rows (e : X ⊆ Y) (p : α → Bool) : X.filter p ⊆ Y.filter p := by
  intro x h
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨e a,b⟩

end Ternary.OleariaFilter
