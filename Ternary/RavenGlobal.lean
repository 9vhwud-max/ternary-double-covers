import Ternary.RavenVolume

/-! Sum the ordered arc costs over the actual panels and masks. -/
namespace Ternary.Raven
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

theorem sky (d : Nat) :
    Lower.mass (Fruitcrow.fullStar d) (fun _ => 2)=2*3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let v := Lower.mass (Fruitcrow.fullStar d) (fun _ => 2)
    change v+v+v=2*3^(d+1)
    unfold v
    rw [ih,Nat.pow_succ];omega

theorem whole (h : Mixed A M) : volume A+2*volume M=2*3^d := by
  have f : (fun x => tally A x+2*tally M x)=(fun _ => 2) := funext h
  have w := congrArg (Lower.mass (Fruitcrow.fullStar d)) f
  rw [mass_add,mass_mul,mass_tally,mass_tally,sky] at w
  exact w

theorem aggregate (p : ∀ C∈V, Panel C) (t : ∀ C∈V, Twice C) :
    34*total V arcs + 12*groups V ≤ 3*volume V.flatten+12*V.flatten.length := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons C V ih =>
    have k := ih (fun _ m => p _ (List.mem_cons_of_mem _ m))
      (fun _ m => t _ (List.mem_cons_of_mem _ m))
    have f := priced (p C List.mem_cons_self) (t C List.mem_cons_self)
    have y : Greylag.live C≤C.length := by unfold Greylag.live;split <;> omega
    have l : volume (C++V.flatten)=volume C+volume V.flatten := by simp [volume,total]
    simp only [total_cons,groups,List.flatten_cons,List.length_append,l] at k ⊢
    omega

theorem global_bound (h : Mixed V.flatten M) (e : Solid V) (p : ∀ C∈V, Panel C) :
    34*total V arcs+12*groups V+6*volume M ≤ 6*3^d+12*V.flatten.length := by
  have := aggregate p (fun C m => all_twice h e m)
  have := whole h
  omega

end Ternary.Raven
