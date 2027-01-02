import Ternary.NerineTransferFaithful

/-! The column encoder matches every genuine occurrence. -/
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
theorem match_all (X : List α) (B : α → Box d) : Matches X (table B) B := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [table,Matches]
    exact ⟨fun z _ t => faithful _ t,ih _⟩

end Ternary.NerineEscort
