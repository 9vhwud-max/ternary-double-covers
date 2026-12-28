import Ternary.BluethroatDebit

/-! A seven-eighths bound with unbounded cliques and arbitrary small components. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def ShortOrClique (A : List (Box d)) := AllMeet A ∨ A.length≤13

theorem decomposition (h : Mixed A M) (s : ∀ C, Island A C → ShortOrClique C) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      (∀ C∈V, Admissible C) ∧ Mixed V.flatten M := by
  obtain ⟨V,p,g,e⟩ := islands (mixed_even h)
  have q : Mixed V.flatten M := by
    intro y;rw [←perm_hit p];exact h y
  refine ⟨V,p,g,e,?_,q⟩
  intro C m
  rcases s C (e C m) with a|a
  · exact .inl (clique a (all_twice q g m))
  exact .inr a

theorem component (h : Mixed A M) (s : ∀ C, Island A C → ShortOrClique C) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      28*2^d+taxes V≤32*A.length+28*M.length ∧
      7*2^d+9*V.length≤8*A.length+7*M.length ∧
      (A≠[] → 28*2^d<28*(A.length+M.length)+total V debit) := by
  obtain ⟨V,p,g,e,a,q⟩ := decomposition h s
  have f : ∀ R : List (List (Box d)), (∀ C∈R, C≠[]) → Greylag.groups R=R.length := by
    intro R
    induction R with
    | nil => intro _;rfl
    | cons C R ih =>
      intro b
      have u := ih (fun D m => b D (List.mem_cons_of_mem C m))
      have v : Greylag.live C=1 := by simp [Greylag.live,b C List.mem_cons_self]
      change Greylag.live C+Greylag.groups R=R.length+1
      omega
  have z := f V (fun C m => (e C m).1)
  refine ⟨V,p,g,e,?_⟩
  rw [p.length_eq,←z]
  exact ⟨aggregate q g a,averaged q g a,fun r => strict q g
    (List.length_pos_iff.mp (by rw [←p.length_eq];exact List.length_pos_iff.mpr r)) a⟩

theorem obstruction (h : Mixed A M) (z : A≠[])
    (bad : 8*A.length+7*M.length<7*2^d+9) :
    ∃ C, Island A C ∧ 14≤C.length ∧ ¬AllMeet C := by
  apply Classical.byContradiction;intro no
  have s (C) (m : Island A C) : ShortOrClique C := by
    by_cases e : AllMeet C
    · exact .inl e
    exact .inr (Nat.le_of_not_gt (fun t => no ⟨C,m,t,e⟩))
  obtain ⟨V,p,_,_,_,k,_⟩ := component h s
  have : V≠[] := by
    rintro rfl
    exact z (List.length_eq_zero_iff.mp p.length_eq)
  have := List.length_pos_iff.mpr this
  omega

end Ternary.Bluethroat
