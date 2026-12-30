import Ternary.SparrowlarkBudget

/-! A separated-strip conservation law valid for any singleton counts. -/
namespace Ternary.Sparrowlark
open Lower Chart
set_option maxHeartbeats 5380000
set_option maxRecDepth 5386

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
open Snowcap
open Ricebird
open Mannikin
open Goshawk

variable {S : Charting d}

def unused (S : Charting d) (V : List (List (Box d))) (P : Window d → Nat) :=
  scan (Goldcrest.free d) true P - total V (fun C => scan (S C) true P)

theorem conservation (h : Mixed V.flatten M) (g : Solid V) (p : Split S V)
    (r : Compatible S V) (k : ∀ C∈V, C≠[]) :
    2^d*(2^d+awards S V+total M pureFlag) +
      paid S V (spare V M) false + 2*unused S V (spare V M) =
    2^d*(V.flatten.length+M.length+1) + excessRate S V (spare V M) true := by
  have a := accounts h g p r k V (fun _ m => m)
  rw [pay_split S V _ true] at a
  have := odd_budget h g
  have := pack_scan p true (spare V M)
  unfold unused
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem no_charge (S : Charting d) (V : List (List (Box d))) (P : Window d → Nat)
    (z : ∀ C∈V, singles (S C)≤1) :
    excessRate S V P true=0 := by
  unfold excessRate
  induction V with
  | nil => rfl
  | cons C V ih =>
    have b : extraRate (S C)=0 := by
      have u := z C List.mem_cons_self
      unfold extraRate
      rcases show singles (S C)=0 ∨ singles (S C)=1 by omega with a|a <;> rw [a] <;> rfl
    rw [total_cons,b,Nat.zero_mul,Nat.zero_add]
    exact ih (fun _ m => z _ (List.mem_cons_of_mem _ m))

theorem separated_bound (h : Mixed V.flatten M) (g : Solid V) (p : Split S V)
    (r : Compatible S V) (k : ∀ C∈V, C≠[]) (z : ∀ C∈V, singles (S C)≤1) :
    2^d+awards S V+total M pureFlag ≤ V.flatten.length+M.length+1 := by
  have a := conservation h g p r k
  rw [no_charge S V _ z,Nat.add_zero] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  omega

end Ternary.Sparrowlark
