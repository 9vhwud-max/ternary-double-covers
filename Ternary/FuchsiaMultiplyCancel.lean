import Ternary.FuchsiaMultiplyPrices

/-! A dyadic gain whenever the score clears the bill. -/
namespace Ternary.FuchsiaMultiply
open Cycle Lift
set_option maxHeartbeats 17690000
set_option maxRecDepth 17696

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
def Large (v : Bool) (j : Nat) (B C : Box n) :=
  K*j+spend v B C≤earn v B C

theorem charge (p : Large v j B C) :
    (2:Rat)^j*(common v B C:Rat)≤funding v B C := by
  have h := compare v B C
  have g := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (scale j) (power (spend v B C)))
    (by rw [←pAdd]; exact pMono one p)
  have w := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g Rat.natCast_nonneg) h
  rw [←Rat.mul_assoc,Rat.mul_comm _ ((2:Rat)^j)] at w
  have pos : 0<z^spend v B C := Rat.pow_pos (by decide +kernel : 0<z)
  by_cases r : (2:Rat)^j*(common v B C:Rat)≤funding v B C
  · exact r
  exact False.elim (Rat.not_lt.mpr w (Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp r) pos))

end Ternary.FuchsiaMultiply
