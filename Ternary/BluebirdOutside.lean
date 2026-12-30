import Ternary.RussetwingInactive

/-! Only mask payments remain away from all shadows. -/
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

def Templates (Z : List (Sheet d)) (V : List (List (Box d))) :=
  ∀ C∈V, ∃ e∈Z, Suitable e C

theorem outside_data (u : Templates Z V) (g : Solid V)
    (v : ∀ e∈Z, ¬Shadow e w) :
    total V (fun C => bit C w)=0 ∧ total V (fun C => charge C w)=0 ∧
      total V (fun C => flag C w)=0 := by
  induction V with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons C V ih =>
    obtain ⟨e,t,f⟩ := u C List.mem_cons_self
    obtain ⟨i,j,k⟩ := silent f.1 (g C List.mem_cons_self) (v e t)
    obtain ⟨a,b,c⟩ := ih (fun _ m => u _ (List.mem_cons_of_mem _ m))
      (fun _ m => g _ (List.mem_cons_of_mem _ m))
    simp [total_cons,i,j,k,a,b,c]

theorem outside_buy (u : Templates Z V) (g : Solid V)
    (l : ∀ y, 1≤points V M y) (v : ∀ e∈Z, ¬Shadow e w) :
    demand V w≤funds V M w := by
  obtain ⟨a,b,c⟩ := outside_data u g v
  have t := l w
  unfold points at t
  rw [a,Nat.zero_add] at t
  rw [demand,funds,b,c,Nat.zero_add,Nat.add_zero]
  exact t

end Ternary.Bluebird
