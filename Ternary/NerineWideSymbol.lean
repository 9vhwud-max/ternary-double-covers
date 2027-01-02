import Ternary.NerineWideSum

/-! Record all third-symbol acceptance tests in order. -/
namespace Ternary.NerineWide
open Cycle Lift
set_option maxHeartbeats 21140000
set_option maxRecDepth 21146

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
def special (C : List (Col α)) := C.map (fun c => c 2)

theorem cons (c : Col α) (C : List (Col α)) :
    special (c::C)=c 2::special C := rfl

theorem length (C : List (Col α)) : (special C).length=C.length :=
  List.length_map _

end Ternary.NerineWide
