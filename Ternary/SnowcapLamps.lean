import Ternary.DawncallerSpare

/-! The parity of a window is common to all tests. -/
namespace Ternary.Snowcap
open Lower Chart
set_option maxHeartbeats 5340000
set_option maxRecDepth 5346

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk
open Dawncaller

variable {S : Charting d}

theorem factor_lamp (e : Sheet d) (t : Bool) (w : Window d) :
    lamp e t w = strip e w * lamp (Goldcrest.free d) t w := by
  induction d generalizing t with
  | zero => cases t <;> rfl
  | succ d ih =>
    rw [strip_succ,lamp,lamp,Goldcrest.free]
    simp only [port,Nat.one_mul,Nat.mul_assoc]
    rw [ih e.2]

theorem dark (p : ∀ C∈V, Separated e (S C)) (a : strip e w=1) :
    total V (fun C => strip (S C) w)=0 := by
  induction V with
  | nil => rfl
  | cons C V ih =>
    rw [total_cons,p C List.mem_cons_self w a,Nat.zero_add]
    exact ih (fun D m => p D (List.mem_cons_of_mem _ m))

theorem single_use (p : Split S V) (w : Window d) :
    total V (fun C => strip (S C) w)≤1 := by
  induction V with
  | nil => exact Nat.zero_le _
  | cons C V ih =>
    have h := List.pairwise_cons.mp p
    rw [total_cons]
    rcases strip01 (S C) w with a|a
    · rw [a,Nat.zero_add];exact ih h.2
    rw [a,dark h.1 a];exact Nat.le_refl _

theorem packed (p : Split S V) (t : Bool) (w : Window d) :
    total V (fun C => lamp (S C) t w)≤lamp (Goldcrest.free d) t w := by
  have h := Nat.mul_le_mul_left (lamp (Goldcrest.free d) t w) (single_use p w)
  rw [Nat.mul_one,←total_scale] at h
  simp only [factor_lamp (S _) t w,Nat.mul_comm _ (lamp (Goldcrest.free d) t w)]
  exact h

end Ternary.Snowcap
