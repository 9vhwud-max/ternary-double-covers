import Ternary.NerineExtentLarge

/-! Every projected third-letter cell has constant positive multiplicity. -/
namespace Ternary.NerineConsequence
open Cycle Lift
set_option maxHeartbeats 21190000
set_option maxRecDepth 21196

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
open NerineJoin
open NerinePrice
open NerineTrace
open NerineExtent
theorem every (h : Rail k C X Y) (u : Y.length=2^C.length) :
    EvenCells Y (special C) := even (centred h u)

end Ternary.NerineConsequence
