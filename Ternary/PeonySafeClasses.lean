import Ternary.PeonySafePermute

/-! Separate the zero, ordinary and double cells. -/
namespace Ternary.PeonySafe
open Cycle Lift
set_option maxHeartbeats 22090000
set_option maxRecDepth 22096

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
theorem values (h : Safe X P k) (e : S.Sublist P) :
    bill X S=0 ∨ bill X S=X.length ∨ bill X S=2*X.length := by
  obtain ⟨j,t⟩ := h.exacts _ e
  have l : j≤2 := Nat.le_of_mul_le_mul_left (by rw [←t,Nat.mul_comm];exact h.cap _ e) h.pos
  have b : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases b with rfl | rfl | rfl <;> simp [t,Nat.mul_comm]

end Ternary.PeonySafe
