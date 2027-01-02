import Ternary.MagnoliaMergeIdentity

/-! Squaring the degree envelope gives a single exponential in the mark threshold. -/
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

theorem compare {n E : Nat} (e : 2^(2*n+4)*E≤2^(5*2^n)) :
    (4*(2^(n+1))^2*E)^2 ≤ 2^(5*2^(n+1)) := by
  rw [identity,Nat.pow_succ 2 n,← Nat.mul_assoc, Nat.pow_mul 2 (5*2^n)]
  exact Nat.pow_le_pow_left e 2

end Ternary.MagnoliaMerge
