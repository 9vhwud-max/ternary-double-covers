import Ternary.FuchsiaCountMass

/-! Counting ordered partner occurrences with multiplicity. -/
namespace Ternary.FuchsiaCount
open Cycle Lift
set_option maxHeartbeats 17700000
set_option maxRecDepth 17706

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
def due (v : Bool) (j : Nat) (B C : Box n) : Nat :=
  if K*j+spend v B C≤earn v B C then common v B C else 0

def demand (v : Bool) (j : Nat) (B : Box n) (A : List (Box n)) :=
  total A (due v j B)

theorem onePair (v : Bool) (j : Nat) (B C : Box n) :
    (2:Rat)^j*(due v j B C:Rat)≤funding v B C := by
  unfold due
  split
  · exact charge (by assumption)
  · rw [Rat.natCast_ofNat,Rat.mul_zero]
    exact sufficient _ _ _

end Ternary.FuchsiaCount
