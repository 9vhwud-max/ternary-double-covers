import Ternary.PrimroseCeilingTotal

/-! Compute the exact integer count for one positive parity. -/
namespace Ternary.PrimroseTight
open Cycle Lift
set_option maxHeartbeats 23360000
set_option maxRecDepth 23366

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
theorem exact_count (h : Fair X R) (g : ∀ x∈X, p x=code R x) (w : 0<a+b) :
    mass a b X (p::R) = ((a+b)^(R.length+1)+a^(R.length+1))*X.length := by
  obtain ⟨u,_,v⟩ := ratio w
  apply Rat.natCast_inj.mp
  rw [←PrimroseCube.convert v,ProteaMain.equality h g,List.length_cons,
    Rat.natCast_mul,Rat.natCast_add,←raised v]
  grind

end Ternary.PrimroseTight
