import Ternary.JasmineSparsePayment

/-! A linear consequence of a single sparse threshold. -/
namespace Ternary.JasmineSparse
open Cycle Lift
set_option maxHeartbeats 19220000
set_option maxRecDepth 19226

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
theorem cancel {M Y E k P b : Nat} (d : 0<Y) (w : 2≤q)
    (t : H*P≤b*M) (p : q*H*(2*n)≤(q-1)*Y)
    (e : k*yieldAt q Y (2*(n*M)) E≤q*H*yieldAt q Y (2*(n*M)) P) :
    k*E≤(q*b+1)*M := by
  have f := Nat.mul_le_mul_left (q*((q-1)*Y)) t
  have a := Nat.mul_le_mul_right M p
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<q-1 by omega) d)
  unfold yieldAt at e
  have c : k*(((q-1)*Y)*E)≤k*((q-1)*Y*E+2*(n*M)) :=
    Nat.mul_le_mul_left k (Nat.le_add_right _ _)
  grind

end Ternary.JasmineSparse
