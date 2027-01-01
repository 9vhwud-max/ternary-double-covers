import Ternary.FuchsiaSelectSites

/-! A strict fraction bound beyond two binary steps. -/
namespace Ternary.FuchsiaSelect
open Cycle Lift
set_option maxHeartbeats 17730000
set_option maxRecDepth 17736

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
open FuchsiaLocal
theorem coarse (h : Double A) (v : Bool) (j : Nat) (B : Box n) :
    2^j*demand v (j+2) B A≤room v B := by
  have b := ordered h v (j+2) B
  rw [Nat.pow_add] at b
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<high)
  apply Nat.le_trans _ b
  rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_right_comm low]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Ternary.FuchsiaSelect
