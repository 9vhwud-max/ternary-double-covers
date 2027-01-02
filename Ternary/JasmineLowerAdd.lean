import Ternary.JasmineReachSum

/-! The two truncated potentials have the same growth rate. -/
namespace Ternary.JasmineLower
open Cycle Lift
set_option maxHeartbeats 19170000
set_option maxRecDepth 19176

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
theorem add (p : Rows D c q g A) (p' : Rows D c q g' A)
    (h : 0<r) (u : r*(j+l)≤D) (t : n≤l*r^2) (H : Nat) :
    2^j*c*(K g A H+K g' A H)≤
    q*(2^j*c)*H*(V g A H+V g' A H)+H*(2*(n*(A.length*2^n))) := by
  have z := Nat.add_le_add (regular p h u t H) (regular p' h u t H)
  rw [Nat.mul_add,Nat.mul_add (q*_*H),Nat.two_mul,Nat.mul_add H,
    Nat.add_add_add_comm (q*_*H*_)]
  exact z

end Ternary.JasmineLower
