import Ternary.FinchSingle

/-! Pay tight prices for zero, one, two or three active directions. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

theorem loose_budget (H : Hub L s o) (U : Loose L i j k) : Budget L s o i j k := by
  apply budget_of
  rw [net_loose U,net_loose U.swap,net_loose U.turn,loose_offer U,loose_offer U.swap,
      loose_offer U.turn,U.ticket_eq,U.swap.ticket_eq,U.turn.ticket_eq]
  have z : price L s i j k = 4*min 3 (count L i j k-2) := by
    simp [price,charge3,present,U.a,U.b,U.c]
  rw [z]
  have ca : count L j i k = count L i j k := by unfold count; rw [cube12 j i]
  have cb : count L i k j = count L i j k := by unfold count; rw [cube23 i k]
  have cc : count L k j i = count L i j k := by unfold count; rw [cube13 k j]
  have cd : count L j k i = count L i j k := by unfold count; rw [cube23 j k,cube12 j i]
  by_cases a : Active L i j k
  · rw [ite_eq_left a]
    have := U.three H a
    by_cases b : Active L j i k
    · rw [ite_eq_left b]
      have := U.four H a b
      by_cases c : Active L i k j
      · rw [ite_eq_left c]
        have := U.five H a b c
        omega
      · rw [ite_eq_right c]; omega
    · rw [ite_eq_right b]
      by_cases c : Active L i k j
      · have := U.rev.four H a.rev c.rev
        rw [ite_eq_left c]; omega
      · rw [ite_eq_right c]; omega
  · rw [ite_eq_right a]
    by_cases b : Active L j i k
    · rw [ite_eq_left b]
      have := U.swap.three H b
      by_cases c : Active L i k j
      · have := U.turn.four H c b.rev
        rw [ite_eq_left c]; omega
      · rw [ite_eq_right c]; omega
    · rw [ite_eq_right b]
      by_cases c : Active L i k j
      · have := U.turn.three H c
        rw [ite_eq_left c]; omega
      · rw [ite_eq_right c]; omega

end Ternary.Finch
