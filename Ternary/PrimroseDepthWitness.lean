import Ternary.PrimroseDepthObstruction

/-! Produce a point missed by the first class from any double. -/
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
theorem site {L : List (Box d → Bool)} (h : Double (U++V)) (e : Synced U V)
    (s : L.Sublist (readout d)) (w : bill V L=2*2^d) :
    ∃ x, pick id x=L ∧ depth x=L.length ∧ tally U x=0 := by
  obtain ⟨x,rfl⟩ := onto (id : Box d → Box d) s
  exact ⟨x,rfl,(PrimroseIndex.size _ _).symm,(missing h e x).mp w⟩

end Ternary.PrimroseDepth
