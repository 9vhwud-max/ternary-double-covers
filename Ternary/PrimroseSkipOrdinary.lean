import Ternary.PrimroseTraceOther

/-! Pass through either ordinary trit. -/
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
theorem ordinary (h : LinkBill k C P R) (c : Col α) (v : t≠2) :
    LinkBill k (c::C) P (c t::R) := by
  have z : t=0 ∨ t=1 := (show ∀ t : Fin 3, t≠2 → t=0 ∨ t=1 from by decide) t v
  rcases z with rfl | rfl
  · exact NerineJoin.skip h c
  exact PrimroseTrace.other h c

end Ternary.PrimroseSkip
