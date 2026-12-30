import Ternary.BluebirdOutside

/-! The arbitrary-dimensional marked-shadow bound. -/
namespace Ternary.Bluebird
open Lower Chart
set_option maxHeartbeats 5520000
set_option maxRecDepth 5526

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

variable {Z : List (Sheet d)}

theorem certified (g : Solid V) (a : Coherent Z) (t : Templates Z V)
    (l : ∀ w, 1≤points V M w) :
    2^d+Greylag.groups V≤V.flatten.length+M.length := by
  apply transfer_bound a l _ (fun _ => outside_buy t g l)
  intro e m k r p w b C y
  obtain ⟨f,n,u⟩ := t C y
  exact switch p (a e m f n) b u (g C y)

theorem shadow_bound (h : Mixed V.flatten M) (g : Solid V) (a : Coherent Z)
    (t : Templates Z V) :
    2^d+Greylag.groups V≤V.flatten.length+M.length :=
  certified g a t (all_paid h g)

theorem marked_panels (h : Mixed V.flatten M) (g : Solid V) (a : Coherent Z)
    (u : ∀ C∈V, ∃ e∈Z, Starchaser.Fit e C) :
    2^d+Greylag.groups V≤V.flatten.length+M.length := by
  apply shadow_bound h g a
  intro C m
  obtain ⟨e,n,p⟩ := u C m
  exact ⟨e,n,suitable_of_fit p⟩

end Ternary.Bluebird
