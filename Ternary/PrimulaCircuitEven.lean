import Ternary.PrimulaCircuitOdd

/-! Ordinary closure counts the distinguished corner twice. -/
namespace Ternary.PrimulaCircuit
open Cycle Lift
set_option maxHeartbeats 23660000
set_option maxRecDepth 23666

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
theorem tally_wheel (x : Point d) : tally (wheel d) x=1+tally (corner d) x := by
  have a := PrimulaSingle.split false x
  have b := PrimulaSingle.split true x
  rw [Bool.not_false] at a
  rw [Bool.not_true] at b
  have c := twisted_count x
  rw [wheel,count_join]
  omega

end Ternary.PrimulaCircuit
