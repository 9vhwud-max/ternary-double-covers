import Ternary.LantanaDesignGate

/-! The new threshold is the old one times the odd width. -/
namespace Ternary.LantanaDesign
open Cycle Lift
set_option maxHeartbeats 19880000
set_option maxRecDepth 19886

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra

theorem prepend {u : List Nat} {D : Nat} (h : Gate c u D)
    (ha : 2≤a) (e : a=D*c^(2*(u.length+1))) :
    Gate c (oddWidth a::u) (oddWidth a*D) := by
  intro g s v
  rw [enough]
  exact ⟨by unfold oddWidth; omega,h _ _ (surplus ha e v)⟩

end Ternary.LantanaDesign
