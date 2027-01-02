import Ternary.PrimroseSkipOrdinary

/-! Link the two tests at a general coordinate. -/
namespace Ternary.PrimroseSkip
open Cycle Lift
set_option maxHeartbeats 23500000
set_option maxRecDepth 23506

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
theorem head (B : α → Box (d+1)) (t : Fin 3) (x : Point d)
    (h : LinkBill k (table (fun z => (B z).2)) (pick (fun z => (B z).2) x)
      (gates (fun z => (B z).2) x)) :
    LinkBill k (table B) (pick B (t,x)) (gates B (t,x)) := by
  rw [table,open_head]
  by_cases w : t=2
  · subst t
    exact NerineJoin.take h _
  simp only [pick,w,ite_false]
  exact ordinary h _ w

end Ternary.PrimroseSkip
