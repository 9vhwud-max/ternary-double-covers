import Ternary.PrimroseTightInteger

/-! Extract the excess contributed by one dependency. -/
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
theorem tight (h : Fair X R) (g : ∀ x∈X, p x=code R x) :
    total X (p::R)=(2^(R.length+1)+1)*X.length := by
  have t := exact_count h g (show 0<1+1 by decide)
  rw [half,Nat.one_pow] at t
  exact t

end Ternary.PrimroseTight
