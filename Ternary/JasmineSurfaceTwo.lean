import Ternary.JasmineSurfaceDisjoint

/-! A second excess requires more than twice the quota. -/
namespace Ternary.JasmineSurface
open Cycle Lift
set_option maxHeartbeats 19150000
set_option maxRecDepth 19156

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
theorem two (H u v N : Nat) (p : u+v+1≤N) :
    more H u+more H v ≤ more (H+1) N+more (2*H+2) N := by
  unfold more
  split <;> split <;> split <;> split <;> omega

end Ternary.JasmineSurface
