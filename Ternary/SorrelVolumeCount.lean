import Ternary.SorrelFloorTruncate

/-! Incidence counts at or below a specified cutoff. -/
namespace Ternary.SorrelVolume
open Cycle Lift
set_option maxHeartbeats 14930000
set_option maxRecDepth 14936

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
open SorrelBand (Symbol Fee Plan apply4 Positive integrate)
variable {W : Plan n} {p : Fee} {a b c : Rat}
open SorrelScale (cash rate product)
open SorrelTotal (fee load)
open SorrelConstant (total shrink)
open SorrelAccumulate (localWeight plan bridge)
open SorrelUnion (singletons vol)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelPanel (half halves)
open SorrelOpener (shrinkage stages band)
def low (x : Face n) (j : Nat) (b : Box n) :=
  if singletons x b≤j then vol x b else 0

def tail (A : List (Box n)) (x : Face n) (j : Nat) : Nat :=
  (A.map (low x j)).sum

theorem cast (L : List ι) (g : ι → Nat) :
    ((L.map g).sum:Rat)=tot L (fun x => (g x:Rat)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [SorrelSum.cons,List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem bound (A : List (Box n)) (x : Face n) (j : Nat) :
    (tail A x j:Rat)≤2^j*mass A x half := by
  unfold tail mass
  rw [cast,←SorrelSum.scale]
  exact SorrelSum.mono (fun b _ => SorrelFloor.cut j x b)

end Ternary.SorrelVolume
