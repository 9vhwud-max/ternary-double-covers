import Ternary.PrimulaCoreCover

/-! Iterate the same cut on new coordinates. -/
namespace Ternary.PrimulaAdd
open Cycle Lift
set_option maxHeartbeats 23730000
set_option maxRecDepth 23736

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
open PrimulaCut
open PrimulaRemove
open PrimulaStock
open PrimulaHole
open PrimulaCore
def pad (t : Fin 3) (L : List (Box d)) : (n : Nat) → List (Box (d+n))
  | 0 => L
  | n+1 => cut t (pad t L n)

theorem step (t : Fin 3) (L : List (Box d)) (n : Nat) :
    pad t L (n+1)=cut t (pad t L n) := rfl

end Ternary.PrimulaAdd
