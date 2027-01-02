import Ternary.NerineUniformMass

/-! A nonempty balanced sample realizes every answer vector. -/
namespace Ternary.NerineUniform
open Cycle Lift
set_option maxHeartbeats 20930000
set_option maxRecDepth 20936

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
theorem realize (h : Fair X P) (v : 0<X.length) (s : Answers α) :
    ∃ x ∈ X, ∀ p ∈ P, p x = s p := by
  have t := mass h s
  have a : 0 < (fibre X P s).length := Nat.pos_of_ne_zero (by
    intro e
    rw [e,Nat.mul_zero] at t
    omega)
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos a
  exact ⟨x,(belongs s).mp hx⟩

end Ternary.NerineUniform
