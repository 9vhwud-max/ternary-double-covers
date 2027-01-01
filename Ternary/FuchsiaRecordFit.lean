import Ternary.FuchsiaGainBills

/-! Substituting a lower ratio in a local bill. -/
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
abbrev Fits (v : Bool) (s e : Side) (g t : Nat) (q : Rat) :=
  credit v s e=g ∧ debit v s e=t ∧ (cell v s e:Rat)*q≤(radix v s:Rat)*fee (row s) e

def Pay (v : Bool) (s e : Side) :=
  (cell v s e:Rat)*z^credit v s e≤(radix v s:Rat)*fee (row s) e*z^debit v s e

theorem useRatio (h : Fits v s e j l a) (p : z^j≤a*z^l) : Pay v s e := by
  obtain ⟨u,w,r⟩ := h
  unfold Pay
  rw [u,w]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p Rat.natCast_nonneg)
  rw [←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right r (power _)

theorem empty (h : cell v s e=0) : Pay v s e := by
  unfold Pay
  rw [h,Rat.natCast_ofNat,Rat.zero_mul]
  exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (FuchsiaAdmit.price _ _))
    (power _)

end Ternary.FuchsiaRecord
