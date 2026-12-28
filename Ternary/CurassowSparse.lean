import Ternary.CurassowExclusive

/-! The additive bound for arbitrarily many cliques with separate middle positions. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

variable {V : List (List (Box d))}

/-- Positive even components cannot meet each other in a partial double. -/
theorem disjoint (g : Solid V) (p : ∀ x, tally V.flatten x≤2) : V.Pairwise Apart := by
  induction V with
  | nil => exact .nil
  | cons C V ih =>
    have a (x) : tally C x+tally V.flatten x≤2 := by
      have y := p x;rw [List.flatten_cons,joined] at y;exact y
    refine List.pairwise_cons.mpr ⟨?_,ih (fun D m => g D (List.mem_cons_of_mem _ m))
      (fun x => by have := a x;omega)⟩
    rintro D m b t c n ⟨x,y,z⟩
    have := tally_mem t y
    have := tally_mem (List.mem_flatten.mpr ⟨D,m,n⟩) z
    have := at_point (g C List.mem_cons_self) x
    have := a x;omega

def Sparse (A : List (Box d)) := ∀ C D, Island A C → Island A D → Apart C D →
  ∀ t, Middle C t → Middle D t → False

theorem components (h : Mixed A M) (s : ∀ C, Island A C → AllMeet C)
    (q : Sparse A) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      2^d+V.length≤A.length+M.length := by
  obtain ⟨V,p,g,e⟩ := islands (mixed_even h)
  have m : Mixed V.flatten M := by intro x;rw [←perm_hit p];exact h x
  have r := disjoint g (fun x => by have := m x;omega)
  have a : Exclusive V := by
    clear p g m
    unfold Exclusive
    induction V with
    | nil => exact .nil
    | cons C V ih =>
      obtain ⟨u,v⟩ := List.pairwise_cons.mp r
      have y (D) (o : D∈V) := e D (List.mem_cons_of_mem C o)
      exact List.pairwise_cons.mpr ⟨fun D o => q C D (e C List.mem_cons_self) (y D o)
        (u D o), ih y v⟩
  have u := cliques m g (fun C v => s C (e C v)) a
  rw [←p.length_eq] at u
  have z : groups V=V.length := by
    unfold groups
    refine Eq.trans ?_ (Eq.trans (total_const V 1) (Nat.one_mul V.length))
    unfold total;apply congrArg List.sum
    apply List.map_congr_left
    exact fun C v => by simp [Greylag.live,(e C v).1]
  rw [z] at u
  exact ⟨V,p,g,e,u⟩

end Ternary.Curassow
