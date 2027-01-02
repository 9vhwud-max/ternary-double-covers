import Ternary.PrimroseSelectOnto

/-! Evaluate the zero-coordinate price. -/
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
theorem empty (k : Nat) : LinkBill k ([] : List (Col α)) [] [] := by
  intro X Y h
  have v := h.2
  change (X++Y).length=k at v
  rw [List.length_append] at v
  simp [NerineBudget.zero,keep,←v,Nat.add_comm]

end Ternary.PrimroseTrace
