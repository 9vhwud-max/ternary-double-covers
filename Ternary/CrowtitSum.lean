import Ternary.CrowtitSingle

/-! Integer sums for the energy transfer. -/
namespace Ternary.Crowtit
open Lower Chart
set_option maxHeartbeats 3960000
set_option maxRecDepth 4096

open scoped Classical
open Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α β : Type}

def value (V : List α) (f : α → Int) : Int := (V.map f).sum

theorem at_head (x : α) (V : List α) (f : α → Int) :
    value (x::V) f=f x+value V f := by simp [value]

theorem empty (V : List α) {f : α → Int} (z : ∀ x∈V, f x=0) : value V f=0 := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [at_head,z _ (List.mem_cons_self ..),ih (fun x m => z x (List.mem_cons_of_mem _ m))]
    rfl

theorem plus (V : List α) (f g : α → Int) :
    value V (fun x => f x+g x)=value V f+value V g := by
  induction V with
  | nil => rfl
  | cons x V ih => simp only [at_head,ih];omega

theorem subtract (V : List α) (f g : α → Int) :
    value V (fun x => f x-g x)=value V f-value V g := by
  induction V with
  | nil => rfl
  | cons x V ih => simp only [at_head,ih];omega

theorem exchange (V : List α) (W : List β) (f : α → β → Int) :
    value V (fun x => value W (f x))=value W (fun y => value V (fun x => f x y)) := by
  induction V with
  | nil =>
    exact (empty W (f:=fun y => value [] (fun x => f x y)) (fun _ _ => rfl)).symm
  | cons x V ih =>
    simp only [at_head,ih,plus]

theorem mono (V : List α) {f g : α → Int} (u : ∀ x∈V, f x≤g x) : value V f≤value V g := by
  induction V with
  | nil => exact Int.le_refl _
  | cons x V ih =>
    rw [at_head,at_head]
    exact Int.add_le_add (u _ (List.mem_cons_self ..)) (ih (fun y m => u y (List.mem_cons_of_mem _ m)))

end Ternary.Crowtit
