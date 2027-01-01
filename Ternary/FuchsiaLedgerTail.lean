import Ternary.FuchsiaLedgerCombine

/-! An exact exponential tail on either incidence space. -/
namespace Ternary.FuchsiaLedger
open Cycle Lift
set_option maxHeartbeats 17710000
set_option maxRecDepth 17716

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
def low : Nat := 21599999999
def high : Nat := 43200000000

theorem ordered (h : Double A) (v : Bool) (j : Nat) (B : Box n) :
    low*2^j*demand v j B A≤high*room v B := by
  unfold low high
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  have w := Rat.mul_le_mul_of_nonneg_left (totalPrice h v j B)
    (show (0:Rat)≤21600000000 by decide)
  rw [←Rat.mul_assoc (21600000000:Rat),←Rat.mul_assoc (21600000000:Rat),
    show 21600000000*leak=21599999999 by decide +kernel] at w
  grind

end Ternary.FuchsiaLedger
