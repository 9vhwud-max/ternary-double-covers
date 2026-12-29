import Ternary.SnowcockUnit

/-! A nonnegative normalized integral point loss is the incidence of one binary rectangle. -/
namespace Ternary.Snowcock
open Lower Chart
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
open Fieldfare
variable {q : Crane.Cuts n → Nat} {u : Cut}
theorem inside (a : Unit p) (h : ∀ j, p [(j,some (c j))]=0)
    (s : Valid X) (t : p X≠0) : unitBox c X=1 := by
  induction X with
  | nil => rfl
  | cons y Y ih =>
    obtain ⟨j,v⟩ := y
    obtain ⟨e,b⟩ := List.nodup_cons.mp s
    have z : p Y≠0 := fun l => t (zero a.split b e l v)
    have w : ¬(v=none ∨ v=some (c j)) := by
      rintro (rfl|rfl)
      · exact t (a.stars s ⟨j,List.mem_cons_self⟩)
      exact t (member a s List.mem_cons_self (h j))
    rw [unitBox,ih b z,Fieldfare.flag,ite_eq_right w,Nat.one_mul]

theorem equal (a : Divides p) (b : Divides q) (h : p []=q [])
    (t : ∀ {Z}, Valid Z → p Z≤q Z) (s : Valid X) : p X=q X := by
  induction X with
  | nil => exact h
  | cons y Y ih =>
    obtain ⟨j,v⟩ := y
    obtain ⟨e,w⟩ := List.nodup_cons.mp s
    have l (u : Cut) := t (valid_more w e u)
    have := l none;have := l (some 0);have := l (some 1);have := l (some 2)
    have := a w e;have := b w e;have := ih w
    simp only [Greylag.four] at *
    rcases choices v with rfl|rfl|rfl|rfl <;> omega

theorem rectangle (a : Unit p) :
    ∃ c : Fin n → Fin 3, ∀ X : Crane.Cuts n, Valid X → p X=unitBox c X := by
  let c := fun i => Classical.choose (omitted a i)
  have b : ∀ i, p [(i,some (c i))]=0 := fun i => Classical.choose_spec (omitted a i)
  refine ⟨c,fun X s => equal a.split (fun _ _ => split_box c _ _) a.root ?_ s⟩
  intro Z t
  by_cases h : p Z=0
  · omega
  rw [inside a b t h]
  exact a.bound t

end Ternary.Snowcock
