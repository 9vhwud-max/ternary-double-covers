import Ternary.NerineRailStep

/-! Ordinary answers select exactly the same first rows. -/
namespace Ternary.NerineTwo
open Cycle Lift
set_option maxHeartbeats 21130000
set_option maxRecDepth 21136

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
theorem same_first (h : Links (c::C) X Y) :
    X.filter (c 0)=X.filter (c 1) :=
  List.filter_congr (h.1 c List.mem_cons_self)

end Ternary.NerineTwo
