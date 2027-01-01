import Ternary.FuchsiaMultiplyCancel

/-! Natural scores and rational payments on one list. -/
namespace Ternary.FuchsiaCount
open Cycle Lift
set_option maxHeartbeats 17700000
set_option maxRecDepth 17706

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
theorem asRat {α : Type} (L : List α) (f : α → Nat) :
    (total L f:Rat)=tot L (fun x => (f x:Rat)) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [total_cons,Rat.natCast_add,ih,SorrelSum.cons]

theorem funds (h : Double A) (v : Bool) (B : Box n) :
    leak*tot A (funding v B)≤2*(room v B:Rat) := by
  unfold funding
  rw [SorrelSum.scale,←Rat.mul_assoc,Rat.mul_comm leak,Rat.mul_assoc,
    Rat.mul_comm (2:Rat)]
  exact Rat.mul_le_mul_of_nonneg_left (FuchsiaAdmit.budget h B) Rat.natCast_nonneg

end Ternary.FuchsiaCount
