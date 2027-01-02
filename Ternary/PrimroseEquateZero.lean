import Ternary.PrimroseEquateIdentify

/-! Detect the points missed by the first class. -/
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
theorem missing (h : Double (U++V)) (e : Synced U V) (x : Point d) :
    bill V (pick id x)=2*2^d ↔ tally U x=0 := by
  have a := PrimrosePoint.formula (B:=id) (rail h e) x
  rw [List.map_id,Nat.mul_comm _ 2] at a
  constructor
  · intro t
    have z : 2^d*tally U x=0 := by omega
    exact (Nat.mul_eq_zero.mp z).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  intro t
  rwa [t,Nat.mul_zero,Nat.add_zero] at a

end Ternary.PrimroseEquate
