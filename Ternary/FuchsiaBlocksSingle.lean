import Ternary.FuchsiaBlocksPair

/-! Bonuses and conflict charges on singleton rows. -/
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
theorem keep : z^0≤z⁻¹*z^1 := by
  rw [Rat.pow_zero,Rat.pow_one]
  decide +kernel

theorem different : z^0≤(delta*z⁻¹)*z^(1+70*K) := by
  rw [Rat.pow_zero,pAdd,Rat.pow_one,←Rat.mul_assoc,
      show delta*z⁻¹*z=delta by decide +kernel]
  exact conflict

theorem wider : z^(5*Q)≤(2*z⁻¹)*z^1 := by
  rw [Rat.pow_one,show 2*z⁻¹*z=2 by decide +kernel]
  exact boost

end Ternary.FuchsiaBlocks
