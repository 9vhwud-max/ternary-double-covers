import Ternary.PrimulaPadHole

/-! Name the two classes of the padded example. -/
namespace Ternary.PrimulaFormula
open Cycle Lift
set_option maxHeartbeats 23770000
set_option maxRecDepth 23776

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
def first (k n : Nat) := pad 2 (punctured k) n
def second (k n : Nat) := pad 0 (wheel k) n

theorem build (k n : Nat) :
    Double (first k n++second k n) ∧ Synced (first k n) (second k n) :=
  ⟨exact_pad (PrimulaCore.double _) n,
    sync (keep_left (clan_punctured k) n) (keep_right (wheel_clan k) n)⟩

end Ternary.PrimulaFormula
