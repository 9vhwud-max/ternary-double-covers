import Ternary.CoalcrestCount

/-! Splitting the scalar product across first letters. -/
namespace Ternary.Coalcrest
open Lower Chart
set_option maxHeartbeats 3750000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
theorem layers (f g : Window (d+1) → Int) :
    dot (grid (d+1)) f g =
    dot (grid d) (fun x => f (none,x)) (fun x => g (none,x)) +
    (dot (grid d) (fun x => f (some 0,x)) (fun x => g (some 0,x)) +
    (dot (grid d) (fun x => f (some 1,x)) (fun x => g (some 1,x)) +
    dot (grid d) (fun x => f (some 2,x)) (fun x => g (some 2,x)))) := by
  simp only [dot,grid,List.map_append,layer_map,List.sum_append]

variable {α : Type}

theorem swap (V : List α) (f g : α → Int) :
    dot V f g=dot V g f := by simp [dot,Int.mul_comm]

theorem distribute (V : List α) (f g h : α → Int) (a : Int) :
    dot V (fun x => f x+a*g x) h=dot V f h+a*dot V g h := by
  induction V with
  | nil => simp [dot]
  | cons x V ih =>
    have u (k l : α → Int) : dot (x::V) k l=k x*l x+dot V k l := by simp [dot]
    simp only [u,ih]
    grind

theorem distribute_right (V : List α) (f g h : α → Int) (a : Int) :
    dot V h (fun x => f x+a*g x)=dot V h f+a*dot V h g := by
  rw [swap,distribute,swap _ f,swap _ g]

theorem scalar (V : List α) (g h : α → Int) (a : Int) :
    dot V h (fun x => a*g x)=a*dot V h g := by
  have t : dot V h (fun _ => 0)=0 := dot_zero (by simp)
  simpa only [t,Int.zero_add] using distribute_right V (fun _ => 0) g h a

end Ternary.Coalcrest
