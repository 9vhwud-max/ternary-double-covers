import Ternary.MagnoliaSpreadWhole

/-! A short cover in the indicated dimension exceeds the proposed cap. -/
namespace Ternary.MagnoliaSpread
open Cycle Lift
set_option maxHeartbeats 20300000
set_option maxRecDepth 20306

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget
open MagnoliaCover

theorem exceeds (h : Double L) (len : d*L.length≤a*2^d)
    (hb : 0<b) (large : limitAt a b≤d) :
    ∃ v, b<countAt L v := by
  apply Classical.byContradiction
  intro e
  have z := vanish (L:=L) (b:=b) (fun v => Nat.le_of_not_gt (fun w => e ⟨v,w⟩))
  have p := arbitrary h len hb large
  rw [z,Nat.mul_zero] at p
  exact Nat.not_lt_of_ge p (mass_positive h (Nat.lt_of_lt_of_le (limit_pos _ _) large))

end Ternary.MagnoliaSpread
