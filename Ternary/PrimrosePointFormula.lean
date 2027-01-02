import Ternary.PrimrosePointLink

/-! The bill is the scaled multiplicity on the second class. -/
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
theorem formula (h : Rail k (table B) X Y) (x : Point d) :
    bill Y (pick B x)+2^d*tally (X.map B) x=2^d*k := by
  have a := link k B x X Y h
  rw [table_size,PrimroseRead.count] at a
  exact a

end Ternary.PrimrosePoint
