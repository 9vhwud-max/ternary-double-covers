import Ternary.SorrelDemandSetWide

/-! All ordered pairs with repetition. -/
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
def pairs (L : List α) := L.flatMap fun i => L.map fun j => (i,j)

theorem length (L : List α) : (pairs L).length = L.length*L.length := by
  have aux (K : List α) :
      (K.flatMap (fun i => L.map fun j => (i,j))).length=K.length*L.length := by
    induction K with
    | nil => simp
    | cons i K ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
        Nat.add_comm]
  exact aux L

theorem mem {L : List α} {a b : α} : (a,b)∈pairs L ↔ a∈L ∧ b∈L := by
  simp [pairs]

end Ternary.SorrelShiftLoss
