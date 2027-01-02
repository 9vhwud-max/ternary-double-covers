import Ternary.PrimroseWeightBoth

/-! Transfer the delayed exponential estimate to integer weights. -/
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
theorem integer (h : Safe X P k) (w : 0<a+b) :
    (a+b)^k*mass a b X P ≤ ((a+b)^k+a^k)*((a+b)^P.length*X.length) := by
  obtain ⟨u,e,v⟩ := ratio w
  obtain ⟨f,g⟩ := both v X P k
  apply Rat.natCast_le_natCast.mp
  rw [←f,←g]
  exact Rat.mul_le_mul_of_nonneg_left (ProteaMain.power h e) Rat.natCast_nonneg

end Ternary.PrimroseBound
