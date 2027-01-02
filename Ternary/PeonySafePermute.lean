import Ternary.PeonyReadStructure

/-! The complete set of conditions is invariant. -/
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
theorem permute (e : P.Perm Q) (h : Safe X P k) : Safe X Q k := by
  refine ⟨h.pos,is_integral e h.exacts,?_,?_⟩
  · intro S a
    obtain ⟨R,b,_,t⟩ := transport e a X
    rw [←t]
    exact h.cap _ b
  intro S a v
  obtain ⟨R,b,c,t⟩ := transport e a X
  rw [←c]
  exact h.delay _ b (t.trans v)

end Ternary.PeonySafe
