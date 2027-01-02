import Ternary.LantanaAlgebraSurplus

/-! State a sufficient condition as one integer threshold on the initial allowance. -/
namespace Ternary.LantanaDesign
open Cycle Lift
set_option maxHeartbeats 19880000
set_option maxRecDepth 19886

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra

def Gate (c : Nat) (u : List Nat) (D : Nat) :=
  ∀ g s, D*s<g → enough c u g s

theorem initial (c : Nat) : Gate c [] 1 := by
  intro g s h
  rw [Nat.one_mul] at h
  exact h

end Ternary.LantanaDesign
