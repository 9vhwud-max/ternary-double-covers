import Ternary.FuchsiaRecordCarry

/-! Savings on all three paired rows. -/
namespace Ternary.FuchsiaBlocks
open Cycle Lift
set_option maxHeartbeats 17660000
set_option maxRecDepth 17666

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
theorem repeatPair : z^6≤norm⁻¹*z^(1+P) := by
  rw [Nat.add_comm 1]
  exact shift FuchsiaPrice.same 1

theorem movePair : z^(6+2*P)≤((1+tilt)*norm⁻¹)*z^(1+P) := by
  have h := FuchsiaPrice.apart
  rw [←pAdd] at h
  have g : z^(5+P)≤((1+tilt)*norm⁻¹)*z^0 := by
    rw [Rat.pow_zero,Rat.mul_one]
    exact h
  rw [show 6+2*P=5+P+(1+P) by omega]
  simpa only [Nat.zero_add] using shift g (1+P)

theorem tightPair : z^6≤((1-tilt)*norm⁻¹)*z^(1+P+3*P) := by
  have h := FuchsiaPrice.narrow
  rw [←pAdd] at h
  rw [show 1+P+3*P=P+3*P+1 by omega]
  exact shift h 1

end Ternary.FuchsiaBlocks
