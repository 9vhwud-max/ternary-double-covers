import Ternary.PrimulaEqualityFirst

/-! The powers above the accessible range yield no saving. -/
namespace Ternary.PrimulaMain
open Cycle Lift
set_option maxHeartbeats 23850000
set_option maxRecDepth 23856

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
open PrimulaOptimum
open PrimulaForced
open PrimulaBottom
open PrimulaFree
open PrimulaEquality
def saving (d k : Nat) := if max 1 k≤d then 2^(d-max 1 k) else 0

def Best (d k : Nat) :=
  ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧
    (∀ x, depth x<k → 0<tally U x) ∧ (U++V).length+saving d k=2*2^d ∧
    ∀ L M : List (Box d), Double (L++M) → Synced L M →
      (∀ x, depth x<k → 0<tally L x) → (U++V).length≤(L++M).length

theorem beyond (v : d<k) : Best d k := by
  obtain ⟨U,V,h,e,l,w⟩ := attain d k
  refine ⟨U,V,h,e,l,?_,?_⟩
  · simp [saving,show ¬max 1 k≤d by omega,w]
  intro L M t g b
  rw [w]
  exact limit t g v b

end Ternary.PrimulaMain
