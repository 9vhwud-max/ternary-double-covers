import Ternary.FuchsiaLocalDue

/-! Each observed occurrence pays at least one. -/
namespace Ternary.FuchsiaLocal
open Cycle Lift
set_option maxHeartbeats 17720000
set_option maxRecDepth 17726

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
theorem part {α : Type} {x : α} {L : List α} (f : α → Nat)
    (p : x∈L) : f x≤total L f := by
  induction L with
  | nil => simp at p
  | cons y L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp p with rfl|u
    · omega
    have := ih u
    omega

theorem chargeAt {x : Window n}
    (t : C∈A) (g : Large v j B C) (p : seen v x B=1) (q : seen v x C=1) :
    1≤ticket v j A B x := by
  apply Nat.le_trans _ (part (entry v j x B) t)
  unfold Large at g
  rw [entry,ite_eq_left g,p,q]
  decide

end Ternary.FuchsiaLocal
