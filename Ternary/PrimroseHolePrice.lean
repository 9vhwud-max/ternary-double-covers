import Ternary.PrimroseHoleCriterion

/-! Charge the full exponential deficit from the shallow point condition. -/
namespace Ternary.PrimroseHole
open Cycle Lift
set_option maxHeartbeats 23540000
set_option maxRecDepth 23546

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
theorem price (h : Double (U++V)) (e : Synced U V)
    (b : ∀ x, depth x<k → 0<tally U x) :
    2^k*(2*2^d) ≤ 2^k*(U++V).length+2^d :=
  general h e (fun _ => (criterion h e).mpr b)

end Ternary.PrimroseHole
