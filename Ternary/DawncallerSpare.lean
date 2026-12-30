import Ternary.DawncallerIsolate

/-! The exact signed difference of the two surpluses. -/
namespace Ternary.Dawncaller
open Lower Chart
set_option maxHeartbeats 5330000
set_option maxRecDepth 5336

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk

variable {S : Charting d}

def spare (V : List (List (Box d))) (M : List (Box d)) (w : Window d) :=
  points V M w-1

theorem read_points (p : Split S V) (h : Compatible S V) (m : A∈V)
    (t : Bool) (M : List (Box d)) :
    scan (S A) t (points V M) =
    scan (S A) t (bit A)+scan (S A) t (fun w => total M (mark w)) := by
  rw [←scan_add]
  unfold scan
  apply congrArg (census 1 1)
  funext w
  rcases strip01 (S A) w with x|x
  · have z : lamp (S A) t w=0 := by
      unfold Rockthrush.strip at x;cases t <;> omega
    rw [z,Nat.zero_mul,Nat.zero_mul]
  rw [points,inside p h m x]

theorem read_spare (h : Mixed V.flatten M) (g : Solid V) (e : Sheet d) (t : Bool) :
    scan e t (points V M) = scan e t (fun _ => 1)+scan e t (spare V M) := by
  rw [←scan_add]
  apply congrArg (scan e t)
  funext w
  have := all_paid h g w
  unfold spare;omega

/-- The difference is exact, including any surplus on the even lane. -/
theorem individual (h : Mixed V.flatten M) (g : Solid V) (p : Split S V)
    (r : Compatible S V) (m : A∈V) (k : A≠[]) :
    2^singles (S A)*scan (S A) true (spare V M)+2^d*A.length =
    2^d+CometCore.weight A+2^singles (S A)*scan (S A) false (spare V M) := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ k
  have a := masks (r A m b hb) (apart_masks h m hb)
  have eq (t) := congrArg (fun n => 2^singles (S A)*n)
    ((read_points p r m t M).symm.trans (read_spare h g (S A) t))
  have i := eq false
  have j := eq true
  rw [a] at i
  simp only [Nat.mul_add] at i j
  have := balance (S A)
  obtain ⟨x,y⟩ := exact_lanes (r A m) (all_twice h g m)
  omega

end Ternary.Dawncaller
