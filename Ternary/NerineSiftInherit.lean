import Ternary.NerineSiftIntegral

/-! Integrality survives deletion or restriction to the opposite answer. -/
namespace Ternary.NerineSift
open Cycle Lift
set_option maxHeartbeats 20880000
set_option maxRecDepth 20886

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
theorem reverse_head (h : Integral X (p::P)) :
    Integral X ((fun x => !p x)::P) := by
  intro S hs
  rcases List.sublist_cons_iff.mp hs with e | ⟨Q,rfl,g⟩
  · exact h _ (e.cons _)
  have v := h _ (g.cons p)
  have a := h _ (g.cons_cons p)
  have b : X.length ∣ bill X (p::Q)+bill X ((fun x => !p x)::Q) := by
    rw [halves]
    exact Nat.dvd_mul_left_of_dvd v 2
  exact (Nat.dvd_add_right a).mp b

end Ternary.NerineSift
