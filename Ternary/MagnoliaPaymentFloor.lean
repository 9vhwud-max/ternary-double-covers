import Ternary.MagnoliaTicketCount

/-! Locate a positive threshold between two successive powers of two. -/
namespace Ternary.MagnoliaPayment
open Cycle Lift
set_option maxHeartbeats 20270000
set_option maxRecDepth 20276

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket

theorem locate (n : Nat) : ∃ k : Nat, 2^k≤n+1 ∧ n+1<2^(k+1) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨k,h,e⟩ := ih
    by_cases g : n+2<2^(k+1)
    · exact ⟨k,by omega,g⟩
    refine ⟨k+1,by omega,?_⟩
    rw [Nat.pow_succ 2 (k+1)]
    omega

end Ternary.MagnoliaPayment
