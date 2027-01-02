import Ternary.PrimrosePositiveStrict

/-! Every proper substatus of a minimal hole splits the double equally. -/
namespace Ternary.PrimrosePhysical
open Cycle Lift
set_option maxHeartbeats 23560000
set_option maxRecDepth 23566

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
theorem face (h : Double (U++V)) (e : Synced U V) (b : V.length=2^d)
    (x : Point d) (t : tally U x=0)
    (l : ∀ y, depth y<depth x → 0<tally U y) (y : Point d)
    (s : (pick id y).Sublist (pick id x)) (j : depth y<depth x) :
    tally U y=1 ∧ tally V y=1 := by
  apply ones h e
  rw [←b]
  exact PrimrosePositive.strict h e b x t l _ s (by rwa [PrimroseIndex.size,PrimroseIndex.size])

end Ternary.PrimrosePhysical
