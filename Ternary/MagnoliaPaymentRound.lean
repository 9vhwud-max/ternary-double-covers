import Ternary.MagnoliaPaymentFloor

/-! The larger power is at most twice the original threshold. -/
namespace Ternary.MagnoliaPayment
open Cycle Lift
set_option maxHeartbeats 20270000
set_option maxRecDepth 20276

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket

theorem round (hb : 0<b) : ∃ r : Nat, 0<r ∧ b<2^r ∧ 2^r≤2*b := by
  cases b with
  | zero => contradiction
  | succ b =>
    obtain ⟨k,h,e⟩ := locate b
    refine ⟨k+1,Nat.succ_pos _,e,?_⟩
    rw [Nat.pow_succ]
    omega

end Ternary.MagnoliaPayment
