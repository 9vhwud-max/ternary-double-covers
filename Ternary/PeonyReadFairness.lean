import Ternary.PeonyTransportPrice

/-! Recover fair marginals after reordering. -/
namespace Ternary.PeonyRead
open Cycle Lift
set_option maxHeartbeats 22080000
set_option maxRecDepth 22086

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
theorem is_fair (e : P.Perm Q) (h : Fair X P) : Fair X Q := by
  intro S a
  obtain ⟨R,b,_,t⟩ := transport e a X
  exact t.symm.trans (h _ b)

theorem is_integral (e : P.Perm Q) (h : Integral X P) : Integral X Q := by
  intro S a
  obtain ⟨R,b,_,t⟩ := transport e a X
  rw [←t]
  exact h _ b

end Ternary.PeonyRead
