import Ternary.NerineTraceCounts

/-! One second row per binary position gives integral positive marginals. -/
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
theorem centred (h : Rail k C X Y) (u : Y.length=2^C.length) :
    Integral Y (special C) := by
  intro P e
  obtain ⟨_,b,v,_⟩ := value h e
  exact ⟨b,by rw [u,v]⟩

end Ternary.NerineTrace
