import Ternary.JasmineJointUnion

/-! Simultaneous additive deviations under an arbitrary graph tail. -/
namespace Ternary.JasmineDense
open Cycle Lift
set_option maxHeartbeats 19210000
set_option maxRecDepth 19216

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
noncomputable def lack (a : Nat) (A : List (Box n)) :=
  volume (fun x => ¬Uniform a A x)

def due (A : List (Box n)) (H : Nat) :=
  tailMass A H+tailMass A (2*H+1)

theorem joint (A : List (Box n)) (h : 0<r) (u : r*(j+l)≤D)
    (t : n≤l*r^2) (m : 0<c) (e : n+(D+c)≤2*(q*c)) (w : 1≤q) (a : 1≤H) :
    Law q (2^j*c) (2*(n*(A.length*2^n))) H (lack (D+c) A) (due A H) := by
  have f := mixed (rows e true A) (rows e false A) h u t w a
  exact monotone f (union _ _) (paired (partition (by omega)) A H)

end Ternary.JasmineDense
