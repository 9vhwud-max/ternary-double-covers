import Ternary.PrimulaOptimumExist

/-! Every competing synchronized example has at least that many boxes. -/
namespace Ternary.PrimulaOptimum
open Cycle Lift
set_option maxHeartbeats 23800000
set_option maxRecDepth 23806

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
open PrimulaPad
open PrimulaFormula
open PrimulaCost
open PrimulaConstruct
theorem optimum (w : 0<k) (v : k≤d) :
    ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧
      (∀ x, depth x<k → 0<tally U x) ∧ (U++V).length+2^(d-k)=2*2^d ∧
      ∀ L M : List (Box d), Double (L++M) → Synced L M →
        (∀ x, depth x<k → 0<tally L x) → (U++V).length≤(L++M).length := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le v
  have h := PrimulaFormula.build k n
  refine ⟨_,_,h.1,h.2,(PrimulaFormula.readout k n).1,?_,?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact PrimulaConstruct.size w n
  intro L M a e l
  have g := PrimroseHole.price a e l
  rw [equality w n] at g
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right g)
    (Nat.pow_pos (by decide))

end Ternary.PrimulaOptimum
