import Ternary.PrimroseReadTally

/-! Count the distinguished coordinates of a trit word. -/
namespace Ternary.PrimroseIndex
open Cycle Lift
set_option maxHeartbeats 23470000
set_option maxRecDepth 23476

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
def depth : {d : Nat} → Point d → Nat
  | 0,_ => 0
  | _+1,x => depth x.2 + if x.1=2 then 1 else 0

theorem height (x : Point d) : depth x≤d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have v := ih x.2
    rw [depth]
    split <;> omega

end Ternary.PrimroseIndex
