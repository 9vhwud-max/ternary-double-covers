import Ternary.SorrelErrorTest

/-! Selecting a sublist while preserving occurrence labels. -/
namespace Ternary.SorrelCount
open Cycle Lift
set_option maxHeartbeats 14780000
set_option maxRecDepth 14786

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
theorem indexed (H : List α) : (List.finRange H.length).map H.get=H := by
  apply List.ext_getElem
  · simp
  intro i u v
  simp

def onFace (x : Face n) (A : List (Box n)) :=
  (List.finRange A.length).filter fun i => fits x (A.get i)

theorem unique (x : Face n) (A : List (Box n)) : (onFace x A).Nodup :=
  (List.nodup_finRange _).sublist List.filter_sublist

theorem read (x : Face n) (A : List (Box n)) :
    (onFace x A).length=(A.filter (fits x)).length := by
  have z : (A.filter (fits x)).length=
      (((List.finRange A.length).map A.get).filter (fits x)).length :=
    congrArg (fun H => (H.filter (fits x)).length) (indexed A).symm
  rw [z,List.filter_map,List.length_map]
  rfl

end Ternary.SorrelCount
