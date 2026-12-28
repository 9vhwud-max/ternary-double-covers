import Ternary.CurrawongColumn

/-! Sum the two-star terms and the ordered edge fees independently. -/
namespace Ternary.Currawong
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
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

theorem count (p : ∀ C∈V, Panel C) :
    away (costAt V)=2*total V (layer 2) := by
  induction V with
  | nil =>
    have u : costAt ([] : List (List (Box d)))=(fun _ _ => 0) := rfl
    rw [u,away_full _ (fun _ => rfl)]
    simp only [fullSum,sumI_zero,total_nil,Nat.mul_zero]
  | cons C V ih =>
    have r : costAt (C::V)=(fun i j => twoStar C i j+costAt V i j) := by
      funext i j;rw [costAt,total_cons];rfl
    have e := ih (fun _ m => p _ (List.mem_cons_of_mem _ m))
    rw [r,drop_add,e,pair_sum (p C List.mem_cons_self),total_cons,Nat.mul_add]

theorem ordered_edges (V : List (List (Box d))) : away (number V)=total V Raven.arcs := by
  rw [Raven.double_count,away_full]
  · rfl
  intro i
  have r : (fun C : List (Box d) => flag C i i)=fun _ => 0 := by
    funext C
    exact ite_eq_right (Raven.never_loop _ _)
  rw [number,r,total_const,Nat.zero_mul]

theorem bound_sum {w : Nat} (h : ∀ i, sidePrice V i≤w) :
    total V (layer 1)≤d*w := by
  have y := sumI_mono h
  rwa [first_layer,constant_sum] at y

end Ternary.Currawong
