import Ternary.NerinePriceValue

/-! The second class has cardinality a multiple of the binary size. -/
namespace Ternary.NerineTrace
open Cycle Lift
set_option maxHeartbeats 21170000
set_option maxRecDepth 21176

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
theorem counts (h : Rail k C X Y) : ∃ b≤k, Y.length=2^C.length*b := by
  obtain ⟨a,b,v,w,_⟩ := value h (List.nil_sublist _)
  rw [zero] at v
  exact ⟨b,by omega,v⟩

end Ternary.NerineTrace
