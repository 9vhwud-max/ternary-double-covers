import Ternary.NeneTrigger

/-! Different panels cannot spend the same first-star point. -/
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

theorem all_lines (e : Solid G) (q : ∀ C∈G, DoubleSide C) (w : Window d) :
    6*total (G.map Row) (fun P => firstBit P w)≤
      total G.flatten (vol (d:=d+1) (none,w)) := by
  induction G with
  | nil => simp
  | cons C G ih =>
    have r := ih (fun _ m => e _ (List.mem_cons_of_mem _ m))
      (fun _ m => q _ (List.mem_cons_of_mem _ m))
    have t := full_line (e C List.mem_cons_self) (q C List.mem_cons_self) w
    have y (f : Box (d+1) → Nat) :
        total (C++G.flatten) f=total C f+total G.flatten f := by simp [total]
    rw [List.map_cons,total_cons,Nat.mul_add,List.flatten_cons,y]
    exact Nat.add_le_add t r

theorem unshared (h : Mixed G.flatten B) (e : Solid G)
    (q : ∀ C∈G, DoubleSide C) (x : Point d) :
    total (G.map Row) (fun P => firstBit P (here x))≤1 := by
  have t := all_lines e q (here x)
  rw [trace_sum] at t
  have k (a : Fin 3) :
      total G.flatten (vol (d:=d+1) (some a,here x))≤2 := by
    change total G.flatten (vol (here (d:=d+1) (a,x)))≤2
    refine Nat.le_trans (Nat.le_of_eq (trace_point G.flatten (a,x))) ?_
    have := h (a,x); omega
  have := k 0;have := k 1;have := k 2;omega

end Ternary.Nene
