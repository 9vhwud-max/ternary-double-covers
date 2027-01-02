import Ternary.MagnoliaInvoiceCollect

/-! Compare the weight exponent with the square of the threshold. -/
namespace Ternary.MagnoliaLedger
open Cycle Lift
set_option maxHeartbeats 20190000
set_option maxRecDepth 20196

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat}
open KolkwitziaBlend
open MagnoliaSize
open MagnoliaHeight
open MagnoliaWeights
open MagnoliaTariff
open MagnoliaFee
open MagnoliaPairs
open MagnoliaShare
open MagnoliaInvoice

theorem weight_exp (hr : 0<r) (E : Nat) :
    (r+3)*(r*E)≤2*(2^r)^2*E := by
  have h := size_bounds hr
  rw [←Nat.mul_assoc,Nat.pow_two,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h.2.1 h.1)

end Ternary.MagnoliaLedger
