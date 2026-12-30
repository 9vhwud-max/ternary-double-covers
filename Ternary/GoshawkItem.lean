import Ternary.MannikinGlobal

/-! Combining the unrestricted price with local odd surplus. -/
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

def bonus (e : Sheet d) := if singles e=0 then 2 else 1
def extraRate (e : Sheet d) := 2^singles e-2
def oddBill (C : List (Box d)) := 2*scan (Goldcrest.free d) true (bit C)
def localPay (P : Window d → Nat) (t : Bool) (e : Sheet d) :=
  2*scan e t P + extraRate e * scan e t P

theorem one_account (h : Mixed V.flatten M) (g : Solid V) (p : Split S V)
    (r : Compatible S V) (m : A∈V) (k : A≠[]) :
    oddBill A + 2^d*bonus (S A) + localPay (spare V M) false (S A) =
    2^d*A.length + localPay (spare V M) true (S A) := by
  have z := individual h g p r m k
  unfold oddBill bonus localPay extraRate
  split
  · next a =>
      have := pure_odd (r A m) a (all_twice h g m)
      simp only [a,Nat.pow_zero,Nat.one_mul] at z
      simp only [a,Nat.pow_zero,show (1:Nat)-2=0 from rfl,Nat.zero_mul]
      omega
  · next a =>
      have l : 0<singles (S A) := by omega
      have t := positive_odd (r A m) l
      have u : 2≤2^singles (S A) :=
        Nat.pow_le_pow_right (by decide : 0<2) (show 1≤singles (S A) from l)
      rw [Nat.sub_mul,Nat.sub_mul]
      have c := Nat.mul_le_mul_right (scan (S A) false (spare V M)) u
      have b := Nat.mul_le_mul_right (scan (S A) true (spare V M)) u
      omega

end Ternary.Goshawk
