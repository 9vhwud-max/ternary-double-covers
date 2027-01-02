import Ternary.PrimrosePhysicalDepth

/-! A point at maximum depth reads the entire list. -/
namespace Ternary.PrimroseEdge
open Cycle Lift
set_option maxHeartbeats 23570000
set_option maxRecDepth 23576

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
open PrimrosePoint
open PrimroseEquate
open PrimroseDepth
open PrimroseHole
open PrimrosePositive
open PrimrosePhysical
theorem full_read (x : Point d) (a : depth x=d) :
    pick (α:=Box d) id x=readout d := by
  apply (PrimroseSelect.sub (id : Box d → Box d) x).eq_of_length
  rw [PrimroseIndex.size,NerineWide.length,table_size,a]

end Ternary.PrimroseEdge
