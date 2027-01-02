import Ternary.PrimroseGapShort

/-! Force universal acceptance below seven quarters. -/
namespace Ternary.PrimroseActual
open Cycle Lift
set_option maxHeartbeats 23440000
set_option maxRecDepth 23446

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
open PrimroseCover
open PrimroseGap
theorem single (h : Double (U++V)) (e : Synced U V)
    (w : 4*(U++V).length < 7*2^d) :
    ∃ p∈readout d, ∀ x∈V, p x=true := by
  obtain ⟨p,R,t,l,_,g⟩ := short h e (k:=2) (by omega)
  have a : R=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst R
  exact ⟨p,List.singleton_sublist.mp t,g⟩

end Ternary.PrimroseActual
