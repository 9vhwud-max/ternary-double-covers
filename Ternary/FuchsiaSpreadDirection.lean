import Ternary.FuchsiaSpreadDifference

/-! Choosing the order by the number of pair sides. -/
namespace Ternary.FuchsiaSpread
open Cycle Lift
set_option maxHeartbeats 17630000
set_option maxRecDepth 17636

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
theorem change (B C : Box n) :
    pairs B + loss C B=pairs C + loss B C := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := ih B.2 C.2
    unfold loss at *
    cases p : B.1 <;> cases q : C.1 <;>
      simp only [events,pairs,p,q,inLetter] <;> omega

theorem orient (h : pairs B≤pairs C) : loss B C≤loss C B := by
  have := change B C
  omega

end Ternary.FuchsiaSpread
