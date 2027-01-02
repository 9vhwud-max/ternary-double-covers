import Ternary.PeonySafeClasses

/-! A positive bill gives a common accepting record. -/
namespace Ternary.PeonyGate
open Cycle Lift
set_option maxHeartbeats 22100000
set_option maxRecDepth 22106

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
theorem witness (e : 0<bill X P) : ∃ x, x∈keep X P := by
  apply List.exists_mem_of_length_pos
  apply Nat.pos_of_ne_zero
  intro t
  rw [bill,t,Nat.mul_zero] at e
  omega

theorem positive (a : x∈keep X P) : 0<bill X P :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (List.length_pos_of_mem a)

end Ternary.PeonyGate
