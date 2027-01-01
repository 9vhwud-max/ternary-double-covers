import Ternary.SorrelDemandSetMask

/-! The common set cannot be small. -/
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
theorem left (b c : Box n) : fresh b c b=0 := by
  unfold fresh
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [singletons,joint]
    simp only [ih,Nat.add_zero]
    by_cases h : thin b.1+thin c.1=0
    · rw [ite_eq_left h]
      exact (show thin b.1=0 by omega)
    rw [ite_eq_right h]
    rfl

theorem fits (p : singles u<m) (q : singles v<m) (s : k+2*m≤n+2) :
    k≤count (joint u v) := by
  have := bound u v
  omega

end Ternary.SorrelDemandSet
