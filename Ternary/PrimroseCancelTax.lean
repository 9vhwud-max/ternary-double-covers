import Ternary.PrimroseGuardTransfer

/-! Eliminate the common area factor. -/
namespace Ternary.PrimroseCancel
open Cycle Lift
set_option maxHeartbeats 23380000
set_option maxRecDepth 23386

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
theorem tax {r t x y : Nat} (w : 0<t) (e : y+t*x=2*(t*t))
    (f : r*y≤(r+1)*(t*t)) : r*t≤r*x+t := by
  have a := congrArg (fun z => r*z) e
  change r*(y+t*x)=r*(2*(t*t)) at a
  rw [Nat.mul_add,Nat.mul_left_comm r t,Nat.mul_left_comm r 2,
    Nat.mul_left_comm r t] at a
  rw [Nat.succ_mul,Nat.mul_left_comm r t] at f
  apply Nat.le_of_mul_le_mul_left _ w
  rw [Nat.mul_add]
  omega

end Ternary.PrimroseCancel
