import Ternary.PrimroseEquateZero

/-! Translate a missed point into a delayed doubled selection. -/
namespace Ternary.PrimroseDepth
open Cycle Lift
set_option maxHeartbeats 23530000
set_option maxRecDepth 23536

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
theorem missed (h : Double (U++V)) (e : Synced U V)
    (v : Delayed (2^d) 1 k V (readout d)) (x : Point d) (t : tally U x=0) :
    k≤depth x := by
  rw [←size (id : Box d → Box d)]
  exact v _ (PrimroseSelect.sub _ _) (by rw [Nat.one_mul,(missing h e x).mpr t])

end Ternary.PrimroseDepth
