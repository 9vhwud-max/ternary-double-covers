import Ternary.PinkwingFlag

/-! Translating an integrated comparison into a bound on box counts. -/
namespace Ternary.Pinkwing
open Lower Chart
set_option maxHeartbeats 5490000
set_option maxRecDepth 5496

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat

theorem volume_bound (V : List (List (Box d))) (M : List (Box d)) :
    census 1 1 (demand V)≤census 1 1 (funds V M) ↔
      2^d+Greylag.groups V≤Greylag.size V M := by
  rw [demand_mass,funds_mass]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _),Nat.mul_le_mul_left _⟩

theorem local_budget (g : regular V) (l : ∀ w, 1≤points V M w) :
    census 1 1 (demand V)≤census 1 1 (funds V M) :=
  (volume_bound _ _).mpr (full_test g (fun w _ => l w))

theorem gluing_bound {Z : List (Sheet d)} (a : Coherent Z)
    (l : ∀ e∈Z, Local e (demand V) (funds V M))
    (v : ∀ w, (∀ e∈Z, ¬Shadow e w) → demand V w≤funds V M w) :
    2^d+Greylag.groups V≤V.flatten.length+M.length := by
  have h := (volume_bound V M).mp (glue a l v)
  rw [flatten_count]
  exact h

end Ternary.Pinkwing
