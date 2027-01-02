import Ternary.PrimulaCutSplit

/-! A cut adds one coordinate without changing any tail tally. -/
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
theorem count_cut (t : Fin 3) (L : List (Box d)) (x : Point (d+1)) :
    tally (cut t L) x=tally L x.2 := by
  rw [cut,count_join,count_front,count_front]
  by_cases e : x.1=t <;> simp [e,Side.hit]

end Ternary.PrimulaCut
