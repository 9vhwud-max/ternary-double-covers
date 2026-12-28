import Ternary.NighthawkOrder

/-! Reorder any mixed cover without changing costs or panel status. -/
namespace Ternary.Nighthawk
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
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}

def orderGroups (R : Order d) (V : List (List (Box d))) :=
  V.map (fun C => C.map (reorder R.read))

theorem same_tally (R : Order d) (C : List (Box d)) (x : Point d) :
    tally (C.map (reorder R.read)) x = tally C (reorder R.back x) := by
  simp [tally,Function.comp_def,perm_hit_one]

theorem ordered_mixed (R : Order d) (h : Mixed V.flatten M) :
    Mixed (orderGroups R V).flatten (M.map (reorder R.read)) := by
  have e : (orderGroups R V).flatten=V.flatten.map (reorder R.read) := by
    simp [orderGroups,List.map_flatten]
  intro x;rw [e,same_tally,same_tally];exact h _

theorem ordered_solid (R : Order d) (h : Mixed V.flatten M) (e : Solid V) :
    Solid (orderGroups R V) := by
  intro C m
  obtain ⟨D,q,rfl⟩ := List.mem_map.mp m
  apply CometCore.even
  intro x
  rw [same_tally];exact all_twice h e q _

theorem ordered_panels (R : Order d) (p : ∀ C∈V, Panel C) :
    ∀ C∈orderGroups R V, Panel C := by
  intro C m
  obtain ⟨D,q,rfl⟩ := List.mem_map.mp m
  intro i
  rcases p D q (R.read i) with u|⟨a,u⟩
  · left
    intro b n;obtain ⟨c,r,rfl⟩ := List.mem_map.mp n
    rw [read_at];exact u c r
  right;refine ⟨a,?_⟩
  intro b n;obtain ⟨c,r,rfl⟩ := List.mem_map.mp n
  rw [read_at];exact u c r

theorem ordered_cost (R : Order d) (V : List (List (Box d))) :
    (orderGroups R V).flatten.length=V.flatten.length ∧
    groups (orderGroups R V)=groups V := by
  induction V with
  | nil => exact ⟨rfl,rfl⟩
  | cons C V ih =>
    have u : orderGroups R (C::V)=C.map (reorder R.read)::orderGroups R V := rfl
    rw [u]
    simp only [List.flatten_cons,List.length_append,List.length_map,ih.1,groups,total_cons]
    have q := ih.2
    unfold groups at q
    rw [q]
    simp [Greylag.live]

end Ternary.Nighthawk
