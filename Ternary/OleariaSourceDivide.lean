import Ternary.OleariaSourceAnswers

/-! Partition the first class using one ordinary and one special letter. -/
namespace Ternary.OleariaSource
open Cycle Lift
set_option maxHeartbeats 21580000
set_option maxRecDepth 21586

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail NerineTwo NerineWide NerineExact NerineSignal
open OleariaShare OleariaLocal OleariaFace OleariaTrigger
variable {U V : List (Box d)}
open OleariaScope
theorem split_first (h : Block k (c::C) X Y) :
    (X.filter (c 0)).length+(X.filter (c 2)).length=X.length := by
  have a := (List.filter_append_perm (c 0) X).length_eq
  have b : X.filter (c 2)=X.filter (fun z => !c 0 z) :=
    List.filter_congr (fun _ s => answers h s)
  rwa [List.length_append,←b] at a

end Ternary.OleariaSource
