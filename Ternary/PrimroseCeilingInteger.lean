import Ternary.PrimroseBoundTotal

/-! Use the unit ceiling without doubled selections. -/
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
theorem limit (h : Safe X P k) (g : ¬Doubles X P) (w : 0<a+b) :
    mass a b X P ≤ (a+b)^P.length*X.length := by
  obtain ⟨u,e,v⟩ := ratio w
  apply Rat.natCast_le_natCast.mp
  rw [←PrimroseCube.convert v,Rat.natCast_mul]
  exact Rat.mul_le_mul_of_nonneg_left (ProteaAll.zero h g e) Rat.natCast_nonneg

end Ternary.PrimroseCeiling
