import Ternary.FuchsiaCostRadix

/-! A joint exponential comparison for actual intersections. -/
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
theorem compare (v : Bool) (B C : Box n) :
    (common v B C:Rat)*z^earn v B C≤funding v B C*z^spend v B C := by
  induction n with
  | zero => cases v <;> change (1:Rat)*z^0≤(1:Rat)*1*z^0 <;> decide +kernel
  | succ n ih =>
    rw [FuchsiaProduct.next,Rat.natCast_mul,collect,bill,separate]
    exact FuchsiaRecord.join (paid v B.1 C.1) (ih B.2 C.2)
      (Rat.mul_nonneg Rat.natCast_nonneg (FuchsiaAdmit.price _ _)) Rat.natCast_nonneg

end Ternary.FuchsiaMultiply
