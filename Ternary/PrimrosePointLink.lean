import Ternary.PrimroseSkipHead

/-! Join the actual and selected readouts in all dimensions. -/
namespace Ternary.PrimrosePoint
open Cycle Lift
set_option maxHeartbeats 23510000
set_option maxRecDepth 23516

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimroseCover PrimroseGap PrimroseLevel PrimroseHalf PrimroseGuard
open NerineTransfer NerineJoin
variable {B : α → Box d} {c : Col α} {t : Fin 3}
open PrimroseRead
open PrimroseIndex
open PrimroseSelect
open PrimroseTrace
open PrimroseSkip
theorem link (k : Nat) (B : α → Box d) (x : Point d) :
    LinkBill k (table B) (pick B x) (gates B x) := by
  induction d with
  | zero => exact PrimroseTrace.empty _
  | succ d ih =>
    rcases x with ⟨t,x⟩
    exact PrimroseSkip.head B t x (ih _ _)

end Ternary.PrimrosePoint
