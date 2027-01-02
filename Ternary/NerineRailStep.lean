import Ternary.NerineRailSplit

/-! A section inherits the same division of rows. -/
namespace Ternary.NerineRail
open Cycle Lift
set_option maxHeartbeats 21120000
set_option maxRecDepth 21126

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
theorem step_at (h : Rail k (c::C) X Y) (t : Fin 3) :
    Rail k C (X.filter (c t)) (Y.filter (c t)) := by
  refine ⟨thinner h.1 (fun _ e => List.mem_cons_of_mem _ e),?_⟩
  rw [←List.filter_append]
  exact section_at h.2 t

end Ternary.NerineRail
