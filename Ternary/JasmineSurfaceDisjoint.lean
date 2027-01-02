import Ternary.JasmineLiftThreshold

/-! Count the two outgoing degrees without counting the origin. -/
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
theorem disjoint {α : Type} {f g : α → Bool} {L : List α} {b : α}
    (p : f b=false) (s : g b=false) (e : ∀ u, f u=true → g u=false) (t : b∈L) :
    (L.filter f).length+(L.filter g).length+1≤L.length := by
  have y : (L.filter f).length+(L.filter g).length=
      (L.filter (fun a => f a || g a)).length := by
    clear t
    induction L with
    | nil => rfl
    | cons u L ih =>
      have := e u
      cases a : f u <;> cases z : g u <;>
        simp [a,z] at * <;> omega
  rw [y]
  exact GentianBalance.absent _ t (by simp [p,s])

end Ternary.JasmineSurface
