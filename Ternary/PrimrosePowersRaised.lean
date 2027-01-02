import Ternary.PrimrosePowersRatio

/-! Clear the denominator at every degree. -/
namespace Ternary.PrimrosePowers
open Cycle Lift
set_option maxHeartbeats 23300000
set_option maxRecDepth 23306

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
theorem raised (v : (b : Rat)*u=(a : Rat)) (k : Nat) :
    ((b^k : Nat) : Rat)*u^k=((a^k : Nat) : Rat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_mul,Rat.pow_succ,
      ←ih,←v]
    grind

end Ternary.PrimrosePowers
