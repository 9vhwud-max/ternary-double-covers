import Ternary.SorrelPackedFractions

/-! Common pair coordinates of two earlier owners. -/
namespace Ternary.SorrelDemandSet
open Cycle Lift
set_option maxHeartbeats 15180000
set_option maxRecDepth 15186

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
def joint : {n : Nat} → Box n → Box n → Face n
  | 0,_,_ => ()
  | _+1,b,c => (if thin b.1+thin c.1=0 then none else some 0, joint b.2 c.2)

def fresh (b c d : Box n) := singletons (joint b c) d

theorem bound (b c : Box n) : n≤count (joint b c)+singles b+singles c := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count,joint,singles,singles]
    have h := ih b.2 c.2
    by_cases z : thin b.1+thin c.1=0
    · simp only [z,ite_true,Option.isNone]
      omega
    simp only [z,ite_false,Option.isNone,Bool.false_eq_true]
    omega

end Ternary.SorrelDemandSet
