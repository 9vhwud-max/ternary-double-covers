import Ternary.PrimrosePositiveOnes

/-! At the first missed level all smaller selections within it are balanced. -/
namespace Ternary.PrimrosePositive
open Cycle Lift
set_option maxHeartbeats 23550000
set_option maxRecDepth 23556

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
theorem strict (h : Double (U++V)) (e : Synced U V)
    (b : V.length=2^d) (x : Point d) (t : tally U x=0)
    (l : ∀ y, depth y<depth x → 0<tally U y) :
    NerineSupport.Strict V (pick id x) := by
  have w := PrimroseGuard.safe (k:=depth x) (rail h e)
  unfold columns at w
  rw [NerineTransfer.table_size] at w
  apply PeonyGate.strict
  · rw [PrimroseIndex.size]
    exact shorten (w b ((criterion h e).mpr l)) (PrimroseSelect.sub _ _)
  rw [b,(missing h e x).mpr t]

end Ternary.PrimrosePositive
