import Ternary.LantanaShapesStart

/-! A verified binary rule retains its exponent under a larger coefficient. -/
namespace Ternary.LantanaSelector
open Cycle Lift
set_option maxHeartbeats 19990000
set_option maxRecDepth 19996

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase
open LantanaChain
open LantanaWhole
open LantanaSignal
open LantanaValues
open LantanaBalance
open LantanaTiming
open LantanaShapes

theorem larger {F G : Nat} (v : KolkwitziaBlend.Rule r q F) (e : F≤G) :
    KolkwitziaBlend.Rule r q G := by
  refine ⟨v.1,Nat.lt_of_lt_of_le v.2.1 e,?_⟩
  intro α X P f hX w
  exact Nat.le_trans (v.2.2 X P f hX w)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e))

end Ternary.LantanaSelector
