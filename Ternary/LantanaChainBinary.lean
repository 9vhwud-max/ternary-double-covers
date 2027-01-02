import Ternary.LantanaChainDegree

/-! A shorter binary rule at every depth greater than one. -/
namespace Ternary.LantanaChain
open Cycle Lift
set_option maxHeartbeats 19920000
set_option maxRecDepth 19926

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase

def shortFee (c n : Nat) := LantanaBound.factor c (short c n) 1

theorem short_rule (n : Nat) :
    KolkwitziaBlend.Rule (n+2) (degreeAt 2 n) (shortFee 2 n) := by
  have e := LantanaLadder.binary (short_enough (by decide : 2≤2) n)
  rw [short_length,short_power] at e
  exact e

end Ternary.LantanaChain
