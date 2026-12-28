import Ternary.RavenFive

/-! One unit per clique, unconditionally up to dimension five. -/
namespace Ternary.Raven
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

theorem through_five (n : d≤5) (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    2^d+groups V≤V.flatten.length+M.length := by
  by_cases s : d<3
  · have t : Exclusive V := by
      clear h e p
      unfold Exclusive
      induction V with
      | nil => exact .nil
      | cons C V ih =>
        refine List.pairwise_cons.mpr ⟨?_,ih⟩
        intro D _ r u _
        obtain ⟨i,j,k,q,a,b,_,_⟩ := u
        omega
    exact additive h e p t
  rcases show d=3 ∨ d=4 ∨ d=5 by omega with rfl|rfl|rfl
  · obtain ⟨q,w⟩ := actual h e p
    have := start_three q w
    have := Nighthawk.refund h e p;omega
  · exact four_axes h e p
  exact five_panels h e p

theorem clique_components (n : d≤5) (h : Mixed A M)
    (s : ∀ C, Island A C → AllMeet C) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      2^d+V.length≤A.length+M.length := by
  obtain ⟨V,p,g,e⟩ := islands (mixed_even h)
  have m : Mixed V.flatten M := by intro x;rw [←perm_hit p];exact h x
  have q (C) (v : C∈V) := Bluethroat.clique (s C (e C v)) (all_twice m g v)
  have u := through_five n m g q
  rw [←p.length_eq] at u
  have z : groups V=V.length := by
    unfold groups
    refine Eq.trans ?_ (Eq.trans (total_const V 1) (Nat.one_mul V.length))
    unfold total;apply congrArg List.sum
    apply List.map_congr_left
    exact fun C v => by simp [Greylag.live,(e C v).1]
  rw [z] at u
  exact ⟨V,p,g,e,u⟩

end Ternary.Raven
