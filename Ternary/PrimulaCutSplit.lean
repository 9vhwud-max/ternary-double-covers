import Ternary.PrimulaRingTop

/-! Partition one factor by a trit and its complement. -/
namespace Ternary.PrimulaCut
open Cycle Lift
set_option maxHeartbeats 23680000
set_option maxRecDepth 23686

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
open PrimulaSolid
open PrimulaSingle
open PrimulaPaths
open PrimulaCircuit
open PrimulaRing
def cut (t : Fin 3) (L : List (Box d)) :=
  front (.one t) L ++ front (.omitOne t) L

theorem double_size (t : Fin 3) (L : List (Box d)) :
    (cut t L).length=2*L.length := by
  rw [cut,List.length_append,len_front,len_front]
  omega

end Ternary.PrimulaCut
