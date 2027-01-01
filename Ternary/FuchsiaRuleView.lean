import Ternary.FuchsiaAdmitSupply

/-! Two kinds of observation on the same alphabet. -/
namespace Ternary.FuchsiaRule
open Cycle Lift
set_option maxHeartbeats 17590000
set_option maxRecDepth 17596

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
open FuchsiaBasis
open FuchsiaStep
open FuchsiaRows
def see (v : Bool) (x : Cut) (s : Side) :=
  if overlap x s=1 ∧ (v=true ∨ x≠none) then 1 else 0

def seen (v : Bool) : {n : Nat} → Window n → Box n → Nat
  | 0,_,_ => 1
  | _+1,x,B => see v x.1 B.1 * seen v x.2 B.2

theorem bit (v : Bool) (x : Window n) (B : Box n) : seen v x B≤1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [seen,see]
    split
    · rw [Nat.one_mul]; exact ih _ _
    · rw [Nat.zero_mul]; exact Nat.zero_le _

end Ternary.FuchsiaRule
