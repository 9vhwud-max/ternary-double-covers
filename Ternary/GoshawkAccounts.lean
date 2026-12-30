import Ternary.GoshawkItem

/-! Exact sum of the parity accounts. -/
namespace Ternary.Goshawk
open Lower Chart
set_option maxHeartbeats 5370000
set_option maxRecDepth 5376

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

variable {S : Charting d}

def awards (S : Charting d) (V : List (List (Box d))) :=
  total V (fun C => bonus (S C))

def paid (S : Charting d) (V : List (List (Box d))) (P : Window d → Nat) (t : Bool) :=
  total V (fun C => localPay P t (S C))

theorem accounts (h : Mixed V.flatten M) (g : Solid V) (p : Split S V)
    (r : Compatible S V) (k : ∀ C∈V, C≠[]) (U : List (List (Box d))) (q : U ⊆ V) :
    total U oddBill + 2^d*awards S U + paid S U (spare V M) false =
    2^d*U.flatten.length + paid S U (spare V M) true := by
  unfold awards paid
  induction U with
  | nil => simp [total]
  | cons C U ih =>
    have m := q (a:=C) List.mem_cons_self
    have := one_account h g p r m (k C m)
    have z := ih (fun _ t => q (List.mem_cons_of_mem _ t))
    simp only [total_cons,List.flatten_cons,List.length_append,Nat.mul_add]
    omega

theorem minimum (S : Charting d) (V : List (List (Box d))) :
    V.length ≤ awards S V := by
  unfold awards
  induction V with
  | nil => exact Nat.le_refl _
  | cons C V ih =>
    rw [total_cons,List.length_cons,bonus]
    split <;> omega

end Ternary.Goshawk
