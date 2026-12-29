import Ternary.HawkfinchSchedule

/-! An antichain bound in every adaptive order. -/
namespace Ternary.Hawkfinch
open Lower Chart
set_option maxHeartbeats 3460000
set_option maxRecDepth 4096

open Greylag Cisticola
variable {a d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
variable {i : Fin (d+1)}
/-- Number of nodes exceeding the cutoff with no strict descendant
exceeding it. A drop below the cutoff is not a permanent stop. -/
def visits (a : Nat) : {r : Nat} → Schedule r → List (Box r) → Nat
  | 0, .done, A => if a<gap A then 1 else 0
  | _+1, .step i next, A =>
      Antpitta.tally a (gap A) (Greylag.four (fun u => visits a (next u) (takeCut A i u)))

theorem square (ha : 0<a) (T : Schedule d) (A : List (Box d)) :
    Antpitta.Ticket a (gap A) (visits a T A) := by
  induction T with
  | done =>
    left
    simp only [gap,Nat.pow_zero]
    omega
  | step i next ih =>
    rw [visits]
    exact Antpitta.count (ih (some 0) _) (ih (some 1) _) (ih (some 2) _) (ih none _)
      (growth A i)

theorem many (ha : 0<a) (T : Schedule d) (w : a<gap A) :
    gap A * gap A ≤ 9*(a*a)*visits a T A :=
  (square ha T A).resolve_left (Nat.not_le_of_lt w)

theorem last {next : Cut → Schedule d} (ha : 0<a)
    (h : Greylag.four (fun u => visits a (next u) (takeCut L i u))=0) :
    gap L≤2*a ∧ (a=1 → a<gap L → gap L=2 ∧ ∀ u, gap (takeCut L i u)=1) := by
  have t (u : Cut) := square ha (next u) (takeCut L i u)
  have r := Antpitta.stop (t (some 0)) (t (some 1)) (t (some 2)) (t none)
    (growth L i) h
  refine ⟨r.1,fun p q => ⟨(r.2 p q).1,?_⟩⟩
  intro u
  obtain ⟨_,b,c,e,f⟩ := r.2 p q
  rcases Rosella.choices u with rfl|rfl|rfl|rfl <;> assumption

end Ternary.Hawkfinch
