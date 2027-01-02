import Ternary.PrimroseCubeConvert

/-! Scale the estimate on the right by an arbitrary number of positions. -/
namespace Ternary.PrimroseWeight
open Cycle Lift
set_option maxHeartbeats 23330000
set_option maxRecDepth 23336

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
theorem factor (v : ((a+b : Nat) : Rat)*u=(a : Rat)) (m n k : Nat) :
    ((((a+b)^k*(m*n) : Nat) : Rat)*(1+u^k)) =
      (((((a+b)^k+a^k)*(m*n)) : Nat) : Rat) := by
  rw [Rat.natCast_mul,Rat.natCast_mul _ (m*n),Rat.natCast_add,←raised v k]
  grind

end Ternary.PrimroseWeight
