import Ternary.MagnoliaTotalUniform

/-! The same height controls the fixed and variable charges simultaneously. -/
namespace Ternary.MagnoliaTotal
open Cycle Lift
set_option maxHeartbeats 20220000
set_option maxRecDepth 20226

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

def height (a t : Nat) := floorBase a ^ (2^(5*t))

theorem costs (hr : 0<r) (a : Nat) :
    ∃ E F, Rule r E F ∧ 2*KolkwitziaReady.invoice r E F a*Dotterel.fee (2*r) ≤ height a (2^r) ∧
      2*KolkwitziaReady.invoice r E F a*4^(2*r) ≤ height a (2^r) := by
  obtain ⟨E,v,e⟩ := schedule hr
  have m := Nat.pow_le_pow_right (base_pos a) e
  have h := MagnoliaInvoice.collect hr a E
  exact ⟨E,_,v,Nat.le_trans h.1 m,Nat.le_trans h.2 m⟩

end Ternary.MagnoliaTotal
