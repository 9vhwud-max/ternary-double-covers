import Ternary.MagnoliaMajorantOrder

/-! The length parameter can also be increased. -/
namespace Ternary.MagnoliaMajorant
open Cycle Lift
set_option maxHeartbeats 20230000
set_option maxRecDepth 20236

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
open MagnoliaMerge
open MagnoliaTotal

theorem base_mono (n : Nat) (h : a≤b) : height a n≤height b n := by
  have e : floorBase a≤floorBase b := by unfold floorBase; omega
  exact Nat.pow_le_pow_left e _

end Ternary.MagnoliaMajorant
