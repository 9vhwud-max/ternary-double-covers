import Ternary.NerineTransferRead

/-! Recover the incidence number from the acceptance bit. -/
namespace Ternary.NerineTransfer
open Cycle Lift
set_option maxHeartbeats 21200000
set_option maxRecDepth 21206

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
theorem faithful (s : Side) (a : Fin 3) : s.hit a=(accepts s a).toNat := by
  cases s <;> simp only [accepts,Side.hit] <;> split <;> rfl

end Ternary.NerineTransfer
