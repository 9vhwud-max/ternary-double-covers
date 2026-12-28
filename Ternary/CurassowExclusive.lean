import Ternary.CurassowTime

/-! A static criterion using only the side table within each ordinary group. -/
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

def Exclusive (V : List (List (Box d))) :=
  V.Pairwise (fun C D => ∀ t, Middle C t → Middle D t → False)

theorem exclusive_time (e : Exclusive V) (p : ∀ C∈V, Panel C ∧ Twice C) :
    V.Pairwise (apartInTime bit) := by
  unfold Exclusive at e
  induction V with
  | nil => exact .nil
  | cons C V ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp e
    have x := p C List.mem_cons_self
    have y (D) (m : D∈V) := p D (List.mem_cons_of_mem C m)
    refine List.pairwise_cons.mpr ⟨?_,ih b y⟩
    intro D m t u v
    exact a D m t (locate x.1 x.2 u) (locate (y D m).1 (y D m).2 v)

/-- Templates can overlap arbitrarily outside their possible middle positions. -/
theorem additive (h : Mixed V.flatten M) (g : Solid V)
    (p : ∀ C∈V, Panel C) (e : Exclusive V) :
    2^d+groups V≤V.flatten.length+M.length :=
  separate h g (fun C m => .inl (p C m))
    (isolated_time V bit (exclusive_time e (fun C m => ⟨p C m,all_twice h g m⟩)))

theorem cliques (h : Mixed V.flatten M) (g : Solid V)
    (p : ∀ C∈V, AllMeet C) (e : Exclusive V) :
    2^d+groups V≤V.flatten.length+M.length :=
  additive h g (fun C m => Bluethroat.clique (p C m) (all_twice h g m)) e

end Ternary.Curassow
