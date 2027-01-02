import Ternary.PrimulaTallerPreserve

/-! Keep a minimum-depth witness when prefixing ordinary letters. -/
namespace Ternary.PrimulaPad
open Cycle Lift
set_option maxHeartbeats 23760000
set_option maxRecDepth 23766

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
open PrimulaAdd
open PrimulaGuard
open PrimulaTaller
theorem witness (x : Point d) (n : Nat) (t : Fin 3) (L : List (Box d)) :
    ∃ y, depth y=depth x ∧ tally (pad t L n) y=tally L x := by
  induction n with
  | zero => exact ⟨x,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,a,b⟩ := ih
    refine ⟨(0,y),a,?_⟩
    exact (count_cut t (pad t L n) (0,y)).trans b

end Ternary.PrimulaPad
