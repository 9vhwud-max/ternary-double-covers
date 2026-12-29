import Ternary.TapaculoAxis

/-! A root drop is possible exactly when every mobile row contains a type-zero position. -/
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
/-- No change of the full nonpoints, but other prices are arbitrary. -/
def Coheres (p q : Crane.Cuts n → Nat) :=
  Twite.Regular q ∧ ∀ X, Valid X → X.length=n → Trogon.Starred X → p X=q X

theorem boundary (e : Coheres p q) : Boundary p q :=
  fun X s l z => Nat.le_of_eq (e.2 X s l z)

theorem keep (e : Coheres p q) : Keeps p q := by
  intro i Y s l _ z
  rw [←e.2 _ s l ⟨i,List.mem_cons_self⟩]
  exact z

theorem necessary (a : R.Pairwise Clash) (m : ∀ r∈R, Guira.Mobile r)
    (e : Coheres (Oropendola.price R) q) (z : q []<Oropendola.price R []) : Clean R := by
  have w := Guira.warm a m
  obtain ⟨X,s,l,t,u⟩ := intercept (Twite.regular a) e.1 (boundary e)
    (transfer e.1 w (keep e)) z (baseBox n)
  have y : ¬Trogon.Starred X := by
    intro d;rw [Fieldfare.stars _ d] at t;contradiction
  intro r h
  apply Classical.byContradiction
  intro b
  have v := present t b
  have k := Guira.leaf a s l
  rw [only a (complete s l) h (by rw [v];decide),v] at k
  have := protected_point e.1 w (keep e) s l y (by omega)
  omega

theorem possible (a : R.Pairwise Clash) (z : Clean R) :
    ∃ q, Coheres (Oropendola.price R) q ∧ q []+1=Oropendola.price R [] := by
  have r := flat a z
  exact ⟨_,⟨Fieldfare.regular (Twite.regular a) r,fun _ _ _ h =>
    (Fieldfare.fixed _ _ h).symm⟩,Fieldfare.drop (Twite.regular a) r⟩

theorem criterion (a : R.Pairwise Clash) (m : ∀ r∈R, Guira.Mobile r) :
    (∃ q, Coheres (Oropendola.price R) q ∧ q []<Oropendola.price R []) ↔ Clean R := by
  constructor
  · rintro ⟨q,e,z⟩;exact necessary a m e z
  intro z
  obtain ⟨q,e,z⟩ := possible a z
  exact ⟨q,e,by omega⟩

end Ternary.Tapaculo
