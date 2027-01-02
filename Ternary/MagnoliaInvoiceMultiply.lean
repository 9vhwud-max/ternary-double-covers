import Ternary.MagnoliaShareScale

/-! Move the doubling factor onto either fee. -/
namespace Ternary.MagnoliaInvoice
open Cycle Lift
set_option maxHeartbeats 20180000
set_option maxRecDepth 20186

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

def charge (r E : Nat) := stamp r E+(7*r+5)

theorem times (hr : 0<r) (a E : Nat) {Y : Nat} (e : 2*Y≤floorBase a^(7*r+5)) :
    2*KolkwitziaReady.invoice r E (LantanaShapes.budget 2 E) a * Y ≤
      floorBase a ^ charge r E := by
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact price_mul (stamp_bound hr a E) e

end Ternary.MagnoliaInvoice
