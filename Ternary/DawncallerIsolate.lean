import Ternary.HumminghawkMiss

/-! A strip isolates its own ordinary group. -/
namespace Ternary.Dawncaller
open Lower Chart
set_option maxHeartbeats 5330000
set_option maxRecDepth 5336

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk

abbrev Charting (d : Nat) := List (Box d) → Sheet d
variable {S : Charting d}

def Compatible (S : Charting d) (V : List (List (Box d))) :=
  ∀ C∈V, Fit (S C) C

def Split (S : Charting d) (V : List (List (Box d))) :=
  V.Pairwise (fun C D => Separated (S C) (S D))

theorem outside (p : ∀ C∈V, Separated e (S C)) (h : Compatible S V)
    (a : strip e w=1) : total V (fun C => bit C w)=0 := by
  induction V with
  | nil => rfl
  | cons C V ih =>
    rw [total_cons,off_strip a (p C List.mem_cons_self) (h C List.mem_cons_self),
      Nat.zero_add]
    exact ih (fun D m => p D (List.mem_cons_of_mem _ m))
      (fun D m => h D (List.mem_cons_of_mem _ m))

theorem inside (p : Split S V) (h : Compatible S V) (m : A∈V)
    (a : strip (S A) w=1) : total V (fun C => bit C w)=bit A w := by
  induction V with
  | nil => cases m
  | cons C V ih =>
    have u := List.pairwise_cons.mp p
    have v : Compatible S V := fun D k => h D (List.mem_cons_of_mem _ k)
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|m
    · rw [outside u.1 v a,Nat.add_zero]
    have q : Separated (S A) (S C) := by
      intro z hz
      exact (strip01 _ _).resolve_right (fun r => by
        have := u.1 A m z r;omega)
    rw [off_strip a q (h C List.mem_cons_self),Nat.zero_add,ih u.2 v m]

end Ternary.Dawncaller
