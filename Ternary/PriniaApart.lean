import Ternary.PotoobirdMeet

/-! Distinct even groups in a mixed cover cannot meet. -/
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

theorem isolate_groups (g : ∀ C∈V, Twice C) (u : ∀ x, tally V.flatten x≤2) :
    V.Pairwise Apart := by
  induction V with
  | nil => exact .nil
  | cons C V ih =>
    have z (x) : tally C x+tally V.flatten x≤2 := by
      rw [←joined];exact u x
    refine List.pairwise_cons.mpr ⟨?_,ih (fun D m => g D (List.mem_cons_of_mem _ m))
      (fun x => by have := z x;omega)⟩
    rintro D m b k c l ⟨x,i,j⟩
    have := z x
    have := g C List.mem_cons_self x
    have := tally_mem k i
    have := tally_mem (List.mem_flatten.mpr ⟨D,m,l⟩) j
    omega

theorem auto_split (S : Charting d) (p : V.Pairwise Apart) (k : ∀ C∈V, C≠[])
    (f : Compatible S V) (t : ∀ C∈V, Tight (S C) C) (z : ∀ C∈V, singles (S C)≤1) :
    Split S V := by
  induction V with
  | nil => exact .nil
  | cons C V ih =>
    have q := List.pairwise_cons.mp p
    refine List.pairwise_cons.mpr ⟨?_,ih q.2
      (fun _ m => k _ (List.mem_cons_of_mem _ m))
      (fun _ m => f _ (List.mem_cons_of_mem _ m))
      (fun _ m => t _ (List.mem_cons_of_mem _ m))
      (fun _ m => z _ (List.mem_cons_of_mem _ m))⟩
    intro D m
    have c : C∈C::V := List.mem_cons_self
    have r := List.mem_cons_of_mem C m
    exact automatic (f C c) (t C c) (k C c) (z C c)
      (f D r) (t D r) (k D r) (z D r) (q.1 D m)

end Ternary.Prinia
