import Ternary.KingquailFace
import Ternary.RollerCollect

/-! Local parity tests supply the required filling condition. -/
namespace Ternary.Pygmyowl
open Lower Chart
set_option maxHeartbeats 6040000
set_option maxRecDepth 6046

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
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird
open Silvercap
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}
open Hookbill
open Kingquail

/-- Empty lists need no available tag. -/
def Tagged (Z : List (Sheet d)) (A : List (Box d)) :=
  A≠[] → ∃ e∈Z, Starchaser.Fit e A

theorem positive_filled (l : ∀ x, 1≤points V M x) : Filled V M [] := by
  intro w
  by_cases a : ∃ C∈V, Active C w
  · exact .inr (.inl a)
  have z (Y : List (List (Box d))) (s : Y ⊆ V) :
      total Y (fun C => bit C w)=0 := by
    induction Y with
    | nil => rfl
    | cons C Y ih =>
      have c : bit C w=0 := by
        apply Classical.byContradiction
        exact fun t => a ⟨C,s List.mem_cons_self,.inl t⟩
      rw [total_cons,c,ih (fun _ m => s (List.mem_cons_of_mem _ m)),Nat.zero_add]
  have t := l w
  rw [points,z V (fun _ m => m)] at t
  exact .inr (.inr (by omega))

theorem tagged_price (s : Solid V) (h : Roller.Tags Z V)
    (l : ∀ x, 1≤points V M x)
    (a : Roller.Limit (Z.map Roller.relax) [] p) :
    2^d+Greylag.groups V≤Greylag.size V M+p := by
  have t : Roller.Tags (Z.map Roller.relax) V := by
    intro C m z
    obtain ⟨e,b,c⟩ := h C m z
    exact ⟨_,List.mem_map.mpr ⟨_,b,rfl⟩,fun _ y => Roller.relaxed (c _ y)⟩
  simpa only [List.length_nil,Nat.add_zero] using
    a s t (fun _ y => y) (positive_filled l)

end Ternary.Pygmyowl
