import Ternary.HazelCubic

/-! Exceptional triples supply a graph of even degree at every vertex, counted with multiplicity. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

theorem flip (h : Five L i j k) : Five L i k j :=
  ⟨h.1.turn, (c23 L i k j).trans h.2.1, h.2.2.2.2, h.2.2.2.1.rev, h.2.2.1⟩

theorem ex_rev (L : List (Box d)) (i j k : Fin d) :
    extra L i j k = extra L i k j := by
  unfold extra
  split
  · next h => rw [ite_eq_left (flip h)]
  · next h => rw [ite_eq_right (fun z => h (flip z))]

theorem ex_zero (L : List (Box d)) (i j : Fin d) : extra L i j j = 0 := by
  unfold extra
  rw [ite_eq_right (fun h => h.1.jk rfl)]

theorem ex_paid (L : List (Box d)) (s : Fin d) (o : Fin d → Z) (i j k : Fin d) :
    2*extra L i j k ≤ ticket L s o i j k + ticket L s o k j i := by
  unfold extra
  split
  · next h =>
      rw [h.1.ticket_eq,h.1.rev.ticket_eq,ite_eq_left h.2.2.1,ite_eq_left h.2.2.1.rev]; decide
  · omega

theorem even_degree (F : Fin d → Fin d → Nat) (s : ∀ i j, F i j = F j i)
    (z : ∀ i, F i i = 0) : sumI (fun i => sumI (F i)) % 2 = 0 := by
  let G (i j : Fin d) := if i < j then F i j else 0
  have p : F = fun i j => G i j + G j i := by
    funext i j; unfold G
    by_cases a : i=j
    · subst i; simp [z]
    by_cases b : i < j
    · simp [b,show ¬j<i by omega]
    simp [b,show j<i by omega,s i j]
  have u (i) : sumI (F i) = sumI (G i) + sumI (fun j => G j i) := by
    conv => lhs; rw [p]
    exact sumI_add _ _
  have t := congrArg sumI (funext u)
  rw [sumI_add,← Sora.transpose G] at t; omega

noncomputable def incidences (L : List (Box d)) (i : Fin d) :=
  sumI fun j => sumI (extra L i j)

theorem inc_even (L : List (Box d)) (i : Fin d) : incidences L i % 2 = 0 :=
  even_degree (extra L i) (ex_rev L i) (ex_zero L i)

end Ternary.Ibis
