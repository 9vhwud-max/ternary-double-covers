import Ternary.PeonyGateWitness

/-! Every smaller selection inside a shortest trigger is ordinary. -/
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
theorem strict (h : Safe X P P.length) (e : bill X P=2*X.length) :
    Strict X P := by
  have t := h.pos
  obtain ⟨x,b⟩ := witness (show 0<bill X P by omega)
  intro S a l
  have w := positive (OleariaFilter.shrink a.subset b)
  rcases values h a with v | v | v
  · omega
  · exact v
  have z := h.delay S a v
  omega

end Ternary.PeonyGate
