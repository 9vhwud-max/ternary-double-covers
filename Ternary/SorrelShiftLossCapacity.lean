import Ternary.SorrelShiftLossPairs

/-! Paying for the whole set of tests. -/
namespace Ternary.SorrelShiftLoss
open Cycle Lift
set_option maxHeartbeats 15190000
set_option maxRecDepth 15196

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
open SorrelDemandSet (fresh joint)
theorem twice (L : List α) (s : L.length≤2*2^r) :
    (pairs L).length≤2^(2*r+2) := by
  rw [length,show 2*r+2=(r+1)*2 by omega,Nat.pow_mul,Nat.pow_two,Nat.pow_succ,Nat.mul_comm (2^r)]
  exact Nat.mul_le_mul s s

theorem stagesMono (s : k≤m) : stages k≤stages m :=
  Nat.div_le_div_right s

end Ternary.SorrelShiftLoss
