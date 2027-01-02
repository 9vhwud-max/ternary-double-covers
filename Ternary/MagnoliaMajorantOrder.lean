import Ternary.MagnoliaTotalBoth

/-! The height is positive and nondecreasing in the threshold. -/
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

theorem positive (a t : Nat) : 0<height a t := Nat.pow_pos (base_pos a)

theorem monotone (a : Nat) (h : n≤N) : height a n≤height a N :=
  Nat.pow_le_pow_right (base_pos a)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 5 h))

end Ternary.MagnoliaMajorant
