import Ternary.NerineEscortLevel

/-! Separate the actual box occurrences into two synchronized classes. -/
namespace Ternary.NerineExact
open Cycle Lift
set_option maxHeartbeats 21220000
set_option maxRecDepth 21226

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail
open NerineTwo
open NerineWide
open NerineJoin
open NerinePrice
open NerineTrace
open NerineExtent
open NerineConsequence NemesiaLabel
open NerineTransfer
open NerineEscort
def columns (d : Nat) := table (fun b : Box d => b)

def Synced (U V : List (Box d)) := Links (columns d) U V

theorem rail {U V : List (Box d)} (h : Double (U++V)) (v : Synced U V) :
    Rail 2 (columns d) U V := by
  refine ⟨v,?_⟩
  apply level_two (B:=fun b => b) h
  simp

end Ternary.NerineExact
