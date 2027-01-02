import Ternary.PrimroseCeilingInteger

/-! Remove the excess from the uniform count. -/
namespace Ternary.PrimroseCeiling
open Cycle Lift
set_option maxHeartbeats 23350000
set_option maxRecDepth 23356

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
theorem quiet (h : Safe X P k) (g : ¬Doubles X P) :
    total X P ≤ 2^P.length*X.length := by
  have t := limit h g (show 0<1+1 by decide)
  rw [half] at t
  exact t

end Ternary.PrimroseCeiling
