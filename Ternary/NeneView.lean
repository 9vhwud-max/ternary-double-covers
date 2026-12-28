import Ternary.NeneAtoms

/-! All mask sides are allowed at the trigger. -/
namespace Ternary.Nene
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow

variable {G : List (List (Box (d+1)))} {B : List (Box (d+1))}

theorem first_view (e : Solid G) (q : ∀ C∈G, DoubleSide C) (w : Window d) :
    bit G.flatten (none,w)=total (G.map Row) (fun P => firstBit P w)%2 := by
  refine (flatten_high e (none,w)).trans ?_
  unfold total;rw [List.map_map]
  apply congrArg (fun l : List Nat => l.sum%2)
  apply List.map_congr_left
  intro C m
  change total C (vol (d:=d+1) (none,w))/2%2=total (Row C) (vol w)%2
  rw [double_sum (q C m),Nat.mul_div_cancel_left _ (by decide)]

theorem branch (h : Mixed G.flatten B) (e : Solid G)
    (p : ∀ C∈G, Panel C) (q : ∀ C∈G, DoubleSide C) :
    Filled (G.map Row ++ atoms (crop none B)) := by
  constructor
  · intro P m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨C,b,rfl⟩ := List.mem_map.mp a
      exact panel_sub (p C b) (fun _ m => m)
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp a
    exact atom_panel b
  intro w
  have u := mixed_charge h (none,w)
  rw [mark_crop,first_view e q] at u
  have t := marked_atoms (crop none B) w
  rw [←t] at u
  simp only [total,List.map_append,List.sum_append] at u ⊢
  exact Nat.le_trans u (Nat.add_le_add (Nat.mod_le _ 2) (Nat.le_refl _))

end Ternary.Nene
