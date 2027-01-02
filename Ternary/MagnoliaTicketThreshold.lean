import Ternary.MagnoliaSetupExact

/-! Work at a strict multiplicity threshold that need not be dyadic. -/
namespace Ternary.MagnoliaTicket
open Cycle Lift
set_option maxHeartbeats 20260000
set_option maxRecDepth 20266

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup

noncomputable def overAt (L : List (Box d)) (b : Nat) (v : Window d) :=
  test (b<countAt L v)

noncomputable def above (L : List (Box d)) (b : Nat) := Brant.tally (overAt L b)

theorem ticket_le (L : List (Box d)) {r b : Nat} (e : b<2^r) (v : Window d) :
    high L r v ≤ overAt L b v := by
  unfold high overAt
  by_cases h : 2^r≤countAt L v
  · rw [yes h,yes (Nat.lt_of_lt_of_le e h)]
    exact Nat.le_refl _
  rw [no h]
  exact Nat.zero_le _

end Ternary.MagnoliaTicket
