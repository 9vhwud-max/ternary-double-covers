import Ternary.SoraAccounts

/-! A single exceptional unit, and only for a five-box support. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

theorem Loose.ticket_rev (U : Loose L i j k) (s : Fin d) (o : Fin d → Z) :
    ticket L s o i j k = ticket L s o k j i := by
  rw [U.ticket_eq,U.rev.ticket_eq]
  split
  · next a => rw [ite_eq_left a.rev]
  · next h => rw [ite_eq_right (fun a => h a.rev)]

theorem Loose.cap (U : Loose L i j k) (H : Hub L s o) :
    Six (ticket L s o) i j k ≤ size3 L i j k + extra L i j k := by
  have t : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨U.ij,U.ik,U.jk⟩
  unfold Six size3
  rw [ite_eq_left t,← U.ticket_rev,← U.swap.ticket_rev,← U.turn.ticket_rev,
    U.ticket_eq,U.swap.ticket_eq,U.turn.ticket_eq]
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
        by_cases e : count L i j k = 5
        · have f : Five L i j k := ⟨U,e,a,b,c⟩
          unfold extra; rw [ite_eq_left f]; omega
        · omega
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

theorem cap_ticket (H : Hub L s o) (i j k : Fin d) :
    Six (ticket L s o) i j k ≤ size3 L i j k + extra L i j k := by
  by_cases h : Loose L i j k
  · exact h.cap H
  · have := ordinary_cap H h; omega

theorem extra_cost (L : List (Box d)) (i j k : Fin d) :
    5 * extra L i j k ≤ size3 L i j k := by
  unfold extra
  split
  · next e =>
      have u := e.1
      have t : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨u.ij,u.ik,u.jk⟩
      unfold size3; rw [ite_eq_left t,e.2.1]; omega
  · omega

end Ternary.Sora
