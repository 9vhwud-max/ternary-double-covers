import Ternary.SorrelScaleRate

/-! The generating function for free coordinates. -/
namespace Ternary.SorrelScale
open Cycle Lift
set_option maxHeartbeats 14820000
set_option maxRecDepth 14826

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
open SorrelBand (Symbol Fee Plan apply4 Positive integrate)
variable {W : Plan n} {p : Fee} {a b c : Rat}
theorem polynomial (W : Plan n) (z : Rat) :
    integrate W (fun x => z^count x)=product W z := by
  induction n with
  | zero => exact Rat.pow_zero z
  | succ n ih =>
    rw [integrate,product,←localId]
    apply congrArg
    funext t
    cases t with
    | none =>
      simp only [count,Option.isNone,ite_true,Rat.pow_succ]
      have h := SorrelGate.scale W.2 (fun x => z^count x) z
      rw [ih] at h
      simp only [Rat.mul_comm z] at h
      exact h
    | some a =>
      simpa only [count,Option.isNone,Bool.false_eq_true,ite_false] using ih W.2

end Ternary.SorrelScale
