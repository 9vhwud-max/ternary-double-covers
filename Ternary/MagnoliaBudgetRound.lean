import Ternary.MagnoliaBudgetBudget

/-! Compare both the required dimension and the tail budget after rounding. -/
namespace Ternary.MagnoliaBudget
open Cycle Lift
set_option maxHeartbeats 20280000
set_option maxRecDepth 20286

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment

theorem charge_le (a : Nat) (e : 2^r≤2*b) (L : List (Box d)) (z : b<2^r) :
    height a (2^r)*tailCount L r ≤ limitAt a b*above L b :=
  Nat.mul_le_mul (MagnoliaMajorant.monotone a e) (tail_le L z)

end Ternary.MagnoliaBudget
