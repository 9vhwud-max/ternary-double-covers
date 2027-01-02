import Ternary.NerineTwoSame

/-! Ordinary answers divide the second rows into complementary lists. -/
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
theorem other (h : Links (c::C) X Y) :
    Y.filter (c 1)=Y.filter (fun x => !c 0 x) := by
  apply List.filter_congr
  intro z v
  have t := h.2 _ List.mem_cons_self z v
  exact (show ∀ a b : Bool, a ≠ b → b=(!a) from by decide) _ _ t

end Ternary.NerineTwo
