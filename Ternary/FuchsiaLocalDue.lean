import Ternary.FuchsiaLedgerTail

/-! Counting paying pairs directly on the observation space. -/
namespace Ternary.FuchsiaLocal
open Cycle Lift
set_option maxHeartbeats 17720000
set_option maxRecDepth 17726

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
open FuchsiaRule
open FuchsiaProduct
open FuchsiaLetters
open FuchsiaSpread
open FuchsiaGain
open FuchsiaRecord
open FuchsiaBlocks
open FuchsiaCost
open FuchsiaMultiply
open FuchsiaCount
open FuchsiaLedger
def entry (v : Bool) (j : Nat) (x : Window n) (B C : Box n) :=
  if K*j+spend v B C≤earn v B C then seen v x B*seen v x C else 0

def ticket (v : Bool) (j : Nat) (A : List (Box n)) (B : Box n) (x : Window n) :=
  total A (entry v j x B)

theorem check (v : Bool) (j : Nat) (B C : Box n) :
    census 1 1 (fun x => entry v j x B C) = due v j B C := by
  unfold entry due
  split
  · rfl
  · rw [census_const,Nat.zero_mul]

theorem integrate (v : Bool) (j : Nat) (A : List (Box n)) (B : Box n) :
    census 1 1 (ticket v j A B)=demand v j B A := by
  unfold ticket demand
  rw [census_total]
  simp only [check]

end Ternary.FuchsiaLocal
