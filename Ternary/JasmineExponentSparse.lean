import Ternary.JasmineSparseCancel

/-! No upper bound on the maximum multiplicity is required. -/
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
theorem sparse (A : List (Box n)) (h : 0<r) (u : r*(j+l)≤D)
    (t : n≤l*r^2) (m : 0<c) (e : n+(D+c)≤2*(q*c)) (w : 2≤q)
    (a : 1≤H) (z : 8*q*H≤2^j) {k b : Nat} (f : k^q≤H)
    (p : H*due A H≤b*(A.length*2^n)) :
    k*lack (D+c) A≤(q*b+1)*(A.length*2^n) :=
  JasmineSparse.cancel (Nat.mul_pos (Nat.pow_pos (by decide)) m) w p (payment w z e)
    (JasmineDense.read A h u t m e (by omega) a f)

end Ternary.JasmineExponent
