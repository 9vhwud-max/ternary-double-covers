import Ternary.MagnoliaMergePower

/-! Choose a rule at each positive depth with a controlled price exponent. -/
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

theorem schedule (hr : 0<r) :
    ∃ E, Rule r E (LantanaShapes.budget 2 E) ∧ MagnoliaInvoice.charge r E ≤ 2^(5*2^r) := by
  cases r with
  | zero => contradiction
  | succ n =>
    obtain ⟨v,e⟩ := LantanaSquare.regular n
    exact ⟨_,v,Nat.le_trans (normalized hr v.1) (MagnoliaMerge.compare e)⟩

end Ternary.MagnoliaTotal
