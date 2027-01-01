import Ternary.FuchsiaRecordFit

/-! Combining payments with rational normalization. -/
namespace Ternary.FuchsiaRecord
open Cycle Lift
set_option maxHeartbeats 17650000
set_option maxRecDepth 17656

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
theorem shift (h : z^j≤a*z^l) (i : Nat) :
    z^(j+i)≤a*z^(l+i) := by
  rw [pAdd,pAdd,←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right h (power _)

theorem join {d : Rat} (h : a*z^j≤b*z^l) (p : c*z^m≤d*z^n)
    (r : 0≤b) (s : 0≤c) : (a*c)*z^(j+m)≤(b*d)*z^(l+n) := by
  rw [pAdd,pAdd]
  have t := mulLe h p (Rat.mul_nonneg s (power m)) (Rat.mul_nonneg r (power l))
  rw [show a*c*(z^j*z^m)=a*z^j*(c*z^m) by grind,
    show b*d*(z^l*z^n)=b*z^l*(d*z^n) by grind]
  exact t

end Ternary.FuchsiaRecord
