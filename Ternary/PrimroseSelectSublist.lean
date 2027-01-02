import Ternary.PrimroseIndexIndex

/-! Preserve the order of the selected tests. -/
namespace Ternary.PrimroseSelect
open Cycle Lift
set_option maxHeartbeats 23480000
set_option maxRecDepth 23486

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
theorem sub (B : α → Box d) (x : Point d) :
    (pick B x).Sublist (special (table B)) := by
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    rw [table,NerineWide.cons]
    simp only [pick]
    split
    · exact (ih _ _).cons_cons _
    · exact (ih _ _).cons _

end Ternary.PrimroseSelect
