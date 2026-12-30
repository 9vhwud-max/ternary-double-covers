import Ternary.PriniaApart

/-! Enforcing the separated-strip bound on mixed covers by panels. -/
namespace Ternary.Prinia
open Lower Chart
set_option maxHeartbeats 5410000
set_option maxRecDepth 5416

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk
open Dawncaller
open Snowcap
open Ricebird
open Mannikin
open Goshawk
open Sparrowlark
open Rufouswing
open Potoobird

def Thin (A : List (Box d)) := ∀ b∈A, d≤pairs b+1

theorem assign (k : ∀ C∈V, C≠[]) (a : ∀ C∈V, Panel C) (y : Thin V.flatten) :
    ∃ S : Charting d, Compatible S V ∧ (∀ C∈V, Tight (S C) C) ∧
      ∀ C∈V, singles (S C)≤1 := by
  have h (C : List (Box d)) : ∃ e, C∈V → Fit e C ∧ Tight e C := by
    by_cases m : C∈V
    · obtain ⟨e,u,v⟩ := tight_exists (a C m)
      exact ⟨e,fun _ => ⟨u,v⟩⟩
    exact ⟨Goldcrest.free d,fun m' => False.elim (m m')⟩
  let S := fun C => Classical.choose (h C)
  have b (C) (m : C∈V) : Fit (S C) C ∧ Tight (S C) C := Classical.choose_spec (h C) m
  refine ⟨S,fun C m => (b C m).1,fun C m => (b C m).2,?_⟩
  intro C m
  obtain ⟨c,r⟩ := List.exists_mem_of_ne_nil _ (k C m)
  have := y c (List.mem_flatten.mpr ⟨C,m,r⟩)
  have := slots ((b C m).1 c r)
  omega

theorem panels (h : Mixed V.flatten M) (g : Solid V) (k : ∀ C∈V, C≠[])
    (a : ∀ C∈V, Panel C) (y : Thin V.flatten) :
    ∃ S : Charting d, Compatible S V ∧ Split S V ∧
       2^d+awards S V+total M pureFlag ≤ V.flatten.length+M.length+1 := by
  obtain ⟨S,f,t,z⟩ := assign k a y
  have j : V.Pairwise Apart := isolate_groups (fun _ m => all_twice h g m)
    (fun x => by have := h x;omega)
  have p := auto_split S j k f t z
  exact ⟨S,f,p,separated_bound h g p f k z⟩

end Ternary.Prinia
