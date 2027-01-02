import Ternary.NerineConsequenceThree

/-! All third-answer patterns belong to one uniform affine space. -/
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
theorem affine (h : Rail k C X Y) (u : Y.length=2^C.length) :
    Closed Y (special C) ∧ ∃ n≤C.length, ∀ y∈Y,
      2^n*(cell Y (special C) y).length=2^C.length := by
  obtain ⟨n,v,z⟩ := NerineFibre.count (centred h u)
  rw [NerineWide.length] at v
  exact ⟨closed (centred h u),n,v,fun y t => (z y t).trans u⟩

end Ternary.NerineConsequence
