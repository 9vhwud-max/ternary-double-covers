import Ternary.JasmineExponentSparse

/-! The exact integer scales for an exponential test. -/
namespace Ternary.JasmineExponent
open Cycle Lift
set_option maxHeartbeats 19230000
set_option maxRecDepth 19236

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
open JasmineDrift JasmineTotal
open JasmineGrowth
open FuchsiaSelect (flag)
open FuchsiaLocal (part)
open GentianVolume (volume)
open HyacinthIncident (Event)
open HyacinthRow
open JasmineProduct
open JasmineBudget
open JasmineNext
open JasmineRaise
open JasmineLift
variable {g' : Box n → Box n → Bool}
open JasmineSurface
open JasmineReach
open JasmineLower
open GentianChannels (span)
variable {v : Bool}
open JasmineLaw
open JasmineBound
open FuchsiaSpread
open JasmineJoint
open JasmineDense
open JasmineSparse
def width (q i : Nat) := i*q+q+3

theorem dyadic (q i : Nat) : 8*q*((2^i)^q) ≤ 2^(width q i) := by
  have e : q≤2^q := by
    induction q with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ]; have := Nat.pow_pos (n:=t) (by decide : 0<2); omega
  rw [width,Nat.pow_add,Nat.pow_add, Nat.pow_mul]
  have p := Nat.mul_le_mul_right ((2^i)^q) (Nat.mul_le_mul_left 8 e)
  exact Nat.le_trans p (Nat.le_of_eq (by rw [show (2:Nat)^3=8 by decide]; ac_rfl))

end Ternary.JasmineExponent
