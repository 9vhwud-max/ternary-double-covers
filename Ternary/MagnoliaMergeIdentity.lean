import Ternary.MagnoliaSquareCompare

/-! The normalizing factor is four times the squared mark threshold. -/
namespace Ternary.MagnoliaMerge
open Cycle Lift
set_option maxHeartbeats 20210000
set_option maxRecDepth 20216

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
open MagnoliaLedger
open MagnoliaSquare

theorem identity (n : Nat) : 4*(2^(n+1))^2=2^(2*n+4) := by
  rw [show 4=(2:Nat)^2 by decide,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  omega

end Ternary.MagnoliaMerge
