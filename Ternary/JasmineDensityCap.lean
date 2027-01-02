import Ternary.JasmineExponentDyadic

/-! A consequence for an arbitrary dyadic threshold. -/
namespace Ternary.JasmineDensity
open Cycle Lift
set_option maxHeartbeats 19240000
set_option maxRecDepth 19246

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
open JasmineExponent
variable {b i : Nat}
theorem cap (A : List (Box n)) (h : 0<r) (u : r*(j+j)≤D)
    (t : n≤j*r^2) (m : 0<c) (e : n+(D+c)≤2*(q*c)) (w : 2≤q)
    (z : width q i=j) (p : (2^i)^q*due A ((2^i)^q)≤b*(A.length*2^n)) :
    2^i*lack (D+c) A≤(q*b+1)*(A.length*2^n) := by
  apply sparse A h u t m e w _ _ (Nat.le_refl _) p
  · exact Nat.pow_pos (Nat.pow_pos (by decide))
  · rw [←z]; exact dyadic q i

end Ternary.JasmineDensity
