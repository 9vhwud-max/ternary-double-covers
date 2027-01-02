import Ternary.PrimroseHalfSum

/-! Recover the unweighted cube at equal charges. -/
namespace Ternary.PrimroseHalf
open Cycle Lift
set_option maxHeartbeats 23310000
set_option maxRecDepth 23316

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
theorem half (X : List α) (P : List (α → Bool)) : mass 1 1 X P=total X P := by
  induction P generalizing X with
  | nil => exact (NerineBudget.zero X).symm
  | cons p P ih =>
    rw [cons,Nat.one_mul,Nat.one_mul,OleariaTrace.split_total,ih,ih]

end Ternary.PrimroseHalf
