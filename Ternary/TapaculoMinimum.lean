import Ternary.TapaculoCriterion

/-! Exact minimum root over all point completions of a mobile signed boundary. -/
namespace Ternary.Tapaculo
open Lower Chart
set_option maxHeartbeats 3210000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
open Fieldfare
variable {q : Crane.Cuts n → Nat} {u : Cut}
open Seabird Piculet
variable {R : List (Row (Fin n))} {r : Row (Fin n)}
def Minimum (p : Crane.Cuts n → Nat) (k : Nat) :=
  (∃ q, Coheres p q ∧ q []=k) ∧ ∀ q, Coheres p q → k≤q []

theorem clean_min (a : R.Pairwise Clash) (m : ∀ r∈R, Guira.Mobile r) (z : Clean R) :
    Minimum (Oropendola.price R) (2^n+R.length-1) := by
  have v := Oropendola.root a
  obtain ⟨q,e,t⟩ := possible a z
  refine ⟨⟨q,e,by omega⟩,?_⟩
  intro y h
  have := separation (Twite.regular a) h.1 (Guira.warm a m) (boundary h) (keep h)
  omega

theorem pinned_min (a : R.Pairwise Clash) (m : ∀ r∈R, Guira.Mobile r) (z : ¬Clean R) :
    Minimum (Oropendola.price R) (2^n+R.length) := by
  refine ⟨⟨_,⟨Twite.regular a,fun _ _ _ _ => rfl⟩,Oropendola.root a⟩,?_⟩
  intro y h
  rw [←Oropendola.root a]
  exact Nat.le_of_not_gt fun l => z (necessary a m h l)

end Ternary.Tapaculo
