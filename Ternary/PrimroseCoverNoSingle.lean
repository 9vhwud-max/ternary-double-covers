import Ternary.PrimroseCoverGeneral

/-! Improve the bound in the absence of a universal coordinate. -/
namespace Ternary.PrimroseCover
open Cycle Lift
set_option maxHeartbeats 23420000
set_option maxRecDepth 23426

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
open PrimroseTotal
open PrimroseBlock
theorem no_single (h : Double (U++V)) (e : Synced U V)
    (b : ∀ p∈readout d, ∃ x∈V, p x=false) :
    7*2^d ≤ 4*(U++V).length := by
  have z := general h e (k:=2)
    (fun v => OleariaRate.two (Nat.pow_pos (by decide)) (Nat.le_of_eq v) b)
  omega

end Ternary.PrimroseCover
