import Ternary.MagnoliaInvoiceMultiply

/-! Use one exponent for the absorption and the conclusion. -/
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

theorem collect (hr : 0<r) (a E : Nat) :
    2*KolkwitziaReady.invoice r E (LantanaShapes.budget 2 E) a*Dotterel.fee (2*r) ≤
      floorBase a ^ charge r E ∧
    2*KolkwitziaReady.invoice r E (LantanaShapes.budget 2 E) a*4^(2*r) ≤
      floorBase a ^ charge r E :=
  ⟨times hr a E (MagnoliaShare.both a r).1,times hr a E (MagnoliaShare.both a r).2⟩

end Ternary.MagnoliaInvoice
