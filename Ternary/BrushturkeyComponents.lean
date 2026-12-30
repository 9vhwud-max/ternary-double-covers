import Ternary.PriniaPanels

/-! Thin mixed covers with any number of clique components. -/
namespace Ternary.Brushturkey
open Lower Chart
set_option maxHeartbeats 5420000
set_option maxRecDepth 5426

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
open Prinia

def Cliques (A : List (Box d)) := ∀ C, Island A C → AllMeet C

theorem grouped (h : Mixed A M) (y : Thin A) (s : Cliques A) :
    ∃ V : List (List (Box d)), A.Perm V.flatten ∧ Solid V ∧
      (∀ C∈V, Island A C) ∧ Mixed V.flatten M ∧
      2^d+V.length+total M pureFlag ≤ A.length+M.length+1 := by
  obtain ⟨V,u,g,k⟩ := islands (mixed_even h)
  have q : Mixed V.flatten M := by
    intro x
    rw [←perm_hit u]
    exact h x
  have m : ∀ C∈V, Panel C := fun C p => Bluethroat.clique (s C (k C p)) (all_twice q g p)
  have t : Thin V.flatten := fun b r => y b (u.mem_iff.mpr r)
  obtain ⟨S,_,_,l⟩ := panels q g (fun C p => (k C p).1) m t
  refine ⟨V,u,g,k,q,?_⟩
  have := Goshawk.minimum S V
  rw [u.length_eq]
  omega

theorem strict_bound (h : Mixed A M) (y : Thin A) (s : Cliques A) (n : A≠[]) :
    2^d+1 ≤ A.length+M.length := by
  obtain ⟨V,u,_,k,q,l⟩ := grouped h y s
  have r := u.length_eq
  cases V with
  | nil =>
    exact False.elim (n (List.length_eq_zero_iff.mp r))
  | cons C V =>
    cases V with
    | nil =>
      have t := k C List.mem_cons_self
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at r q
      have := clique_strict q (s C t) t.1
      omega
    | cons D V =>
      simp only [List.length_cons] at l
      omega

end Ternary.Brushturkey
