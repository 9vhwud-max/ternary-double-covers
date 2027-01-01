import Ternary.FuchsiaRowsTotal

/-! Nonnegative prices for each actual side. -/
namespace Ternary.FuchsiaAdmit
open Cycle Lift
set_option maxHeartbeats 17580000
set_option maxRecDepth 17586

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
theorem valid (B : Box n) : Positive (plan B) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨nonneg _,ih B.2⟩

theorem price (s e : Side) : 0≤fee (row s) e := by
  unfold fee
  have h := SorrelBand.mono (f:=fun _ => 0)
    (g:=fun t => if SorrelError.good t e then 1 else 0)
    (nonneg s) (by intro t; split <;> decide)
  simpa only [SorrelBand.apply4,Rat.mul_zero,Rat.add_zero] using h

theorem positive (B C : Box n) : 0≤load (plan B) C := by
  induction n with
  | zero => exact (by decide : (0:Rat)≤1)
  | succ n ih => exact Rat.mul_nonneg (price _ _) (ih B.2 C.2)

end Ternary.FuchsiaAdmit
