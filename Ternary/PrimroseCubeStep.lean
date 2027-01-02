import Ternary.PrimroseHalfHalf

/-! Remove a factor from the rational recurrence. -/
namespace Ternary.PrimroseCube
open Cycle Lift
set_option maxHeartbeats 23320000
set_option maxRecDepth 23326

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
theorem step (v : ((a+b : Nat) : Rat)*u=(a : Rat)) :
    ((a+b : Nat) : Rat)*(1-u)=(b : Rat) := by
  rw [Rat.natCast_add] at v ⊢
  grind

end Ternary.PrimroseCube
