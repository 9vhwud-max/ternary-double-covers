import Ternary.GoshawkAccounts

/-! Exact global odd-window budget. -/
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

theorem odd_groups (V : List (List (Box d))) :
    2*scan (Goldcrest.free d) true (fun w => total V (fun C => bit C w)) =
      total V oddBill := by
  induction V with
  | nil => simp [total,scan_zero]
  | cons C V ih =>
    simp only [total_cons,scan_add,Nat.mul_add,ih]
    rfl

theorem odd_budget (h : Mixed V.flatten M) (g : Solid V) :
    total V oddBill + 2^d*M.length + 2^d =
    2^d*2^d + 2^d*total M pureFlag + 2*scan (Goldcrest.free d) true (spare V M) := by
  have a := read_spare h g (Goldcrest.free d) true
  unfold points at a
  rw [scan_add] at a
  have := mask_list M
  have := odd_size d
  have := odd_groups V
  omega

def excessRate (S : Charting d) (V : List (List (Box d))) (P : Window d → Nat) (t : Bool) :=
  total V (fun C => extraRate (S C) * scan (S C) t P)

theorem pay_split (S : Charting d) (V : List (List (Box d))) (P : Window d → Nat)
    (t : Bool) :
    paid S V P t=2*total V (fun C => scan (S C) t P) + excessRate S V P t := by
  unfold paid localPay excessRate
  induction V with
  | nil => rfl
  | cons C V ih =>
    simp only [total_cons,Nat.mul_add]
    omega

end Ternary.Sparrowlark
