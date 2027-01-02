import Ternary.PrimroseTraceEmpty

/-! Interchange the ordinary trits in a complementary cell. -/
namespace Ternary.PrimroseTrace
open Cycle Lift
set_option maxHeartbeats 23490000
set_option maxRecDepth 23496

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
theorem other (h : LinkBill k C P R) (c : Col α) :
    LinkBill k (c::C) P (c 1::R) := by
  intro X Y t
  have a := NerineJoin.skip h c X Y t
  rw [NerineEvent.step,NerineTwo.same_first t.1] at a
  exact a

end Ternary.PrimroseTrace
