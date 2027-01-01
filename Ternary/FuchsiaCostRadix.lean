import Ternary.FuchsiaCostProof

/-! Separating the reference size from a local fee. -/
namespace Ternary.FuchsiaCost
open Cycle Lift
set_option maxHeartbeats 17680000
set_option maxRecDepth 17686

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
def funding (v : Bool) (B C : Box n) : Rat := (room v B:Rat)*load (plan B) C

theorem sufficient (v : Bool) (B C : Box n) : 0≤funding v B C :=
  Rat.mul_nonneg Rat.natCast_nonneg (FuchsiaAdmit.positive B C)

theorem separate (v : Bool) (B C : Box (n+1)) :
    funding v B C=((radix v B.1:Rat)*fee (row B.1) C.1)*funding v B.2 C.2 := by
  simp only [funding,room_step,plan,load,Rat.natCast_mul]
  grind

end Ternary.FuchsiaCost
