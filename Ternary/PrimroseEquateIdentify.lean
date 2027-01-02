import Ternary.PrimrosePointFormula

/-! Identify the special bill on an actual double cover. -/
namespace Ternary.PrimroseEquate
open Cycle Lift
set_option maxHeartbeats 23520000
set_option maxRecDepth 23526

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
theorem identify (h : Double (U++V)) (e : Synced U V) (x : Point d) :
    bill V (pick id x)=2^d*tally V x := by
  have a := PrimrosePoint.formula (B:=id) (rail h e) x
  rw [List.map_id] at a
  have b : tally U x+tally V x=2 := by
    simpa only [tally,List.map_append,List.sum_append] using h x
  have y := congrArg (fun t => 2^d*t) b
  change 2^d*(tally U x+tally V x)=2^d*2 at y
  rw [Nat.mul_add] at y
  omega

end Ternary.PrimroseEquate
