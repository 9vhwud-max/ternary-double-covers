import Ternary.NerineEscortMatch

/-! Actual double multiplicities transfer to the column model. -/
namespace Ternary.NerineEscort
open Cycle Lift
set_option maxHeartbeats 21210000
set_option maxRecDepth 21216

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
open NerineConsequence NemesiaLabel
open NerineTransfer
theorem level_two {L : List (Box d)} {B : α → Box d}
    (h : Double L) (g : (X.map B).Perm L) :
    Grid 2 (table B) X :=
  NemesiaPoint.reflect (match_all X B) (NemesiaMatch.double_perm g h)

end Ternary.NerineEscort
