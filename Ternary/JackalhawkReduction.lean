import Ternary.JackalhawkCensus

/-! Only the pair column can evade the physical branch budget. -/
namespace Ternary.Jackalhawk
open Lower Chart
set_option maxHeartbeats 4790000
set_option maxRecDepth 4796

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch

theorem must_pairs (h : CometCore.Twice G) (z : Solid G) (e : G.length=6)
    (n : ¬Fixed G) (r : ¬Pay G 6) :
    orders G none=0 ∧ ∀ i, orders G (some i)=4 := by
  rcases census h z e n with f|⟨x,g,w⟩
  · have t := allocation h (by rw [f];decide) (by rw [f];decide) (by rw [f];decide)
    rw [f,f,f] at t
    exact False.elim (r t)
  cases x with
  | none => exact ⟨g,fun i => w _ (by simp)⟩
  | some i =>
    have t (j) : orders G (some j)≤4 := by
      by_cases q : i=j
      · subst j;omega
      exact Nat.le_of_eq (w _ (by simp [q]))
    have d := allocation h (t 0) (t 1) (t 2)
    apply False.elim
    apply r
    have u : orders G (some 0)-1+(orders G (some 1)-1)+(orders G (some 2)-1)=6 := by
      have := w none (by simp)
      have := twice_length G
      have := t 0
      have := t 1
      have := t 2
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with f|f|f <;> subst i <;> omega
    rwa [u] at d

end Ternary.Jackalhawk
