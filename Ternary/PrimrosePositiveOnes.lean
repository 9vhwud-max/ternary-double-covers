import Ternary.PrimroseHolePrice

/-! A unit bill means both classes contribute one occurrence. -/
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
theorem ones (h : Double (U++V)) (e : Synced U V) (x : Point d)
    (v : bill V (pick id x)=2^d) : tally U x=1 ∧ tally V x=1 := by
  rw [identify h e] at v
  have b : tally U x+tally V x=2 := by
    simpa only [tally,List.map_append,List.sum_append] using h x
  have a : tally V x=1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=d))
      (by rw [Nat.mul_one];exact v)
  omega

end Ternary.PrimrosePositive
