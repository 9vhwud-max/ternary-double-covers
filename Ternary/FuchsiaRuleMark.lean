import Ternary.FuchsiaRuleView

/-! Recovering the unit intersection indicator. -/
namespace Ternary.FuchsiaRule
open Cycle Lift
set_option maxHeartbeats 17590000
set_option maxRecDepth 17596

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
theorem unitProduct (a b : Nat) : a*b=1 ↔ a=1 ∧ b=1 := by
  constructor
  · intro h
    have p : 0<a*b := by omega
    have q := Nat.pos_of_mul_pos_left p
    have r := Nat.pos_of_mul_pos_right p
    have := Nat.le_mul_of_pos_right a q
    have := Nat.le_mul_of_pos_left b r
    omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem marked (x : Window n) (B : Box n) :
    seen true x B=(if vol x B=1 then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seen,see,vol,ih,unitProduct,true_or,and_true]
    split <;> split <;> simp_all

end Ternary.FuchsiaRule
