import Ternary.PrimroseBoundInteger

/-! Specialize to uniform selections. -/
namespace Ternary.PrimroseBound
open Cycle Lift
set_option maxHeartbeats 23340000
set_option maxRecDepth 23346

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
theorem cube (h : Safe X P k) :
    2^k*total X P ≤ (2^k+1)*(2^P.length*X.length) := by
  have t := integer h (show 0<1+1 by decide)
  rw [half,Nat.one_pow] at t
  exact t

end Ternary.PrimroseBound
