import Ternary.FuchsiaProductMatch

/-! Reference volume for each observation. -/
namespace Ternary.FuchsiaLetters
open Cycle Lift
set_option maxHeartbeats 17610000
set_option maxRecDepth 17616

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
def radix (v : Bool) (s : Side) : Nat := if v then 2 else 1+isPair s
def room (v : Bool) (B : Box n) : Nat := 2^(if v then n else pairs B)

theorem room_step (v : Bool) (B : Box (n+1)) :
    room v B=radix v B.1*room v B.2 := by
  cases v <;> cases h : B.1 <;>
    simp only [room,radix,pairs,h,isPair,Bool.false_eq_true,ite_false,ite_true,
      Nat.pow_succ,Nat.mul_comm] <;> simp

theorem self (v : Bool) (B : Box n) : common v B B=room v B := by
  induction n with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [next,ih,room_step]
    have g : ∀ (s : Side), cell v s s=radix v s := by
      intro s
      cases s with
      | one x => clear ih; revert v x; decide
      | omitOne x => clear ih; revert v x; decide
    rw [g]

end Ternary.FuchsiaLetters
