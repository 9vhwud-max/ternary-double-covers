import Ternary.PrimulaBottomZero

/-! In positive dimensions the unrestricted synchronized minimum is attained. -/
namespace Ternary.PrimulaBottom
open Cycle Lift
set_option maxHeartbeats 23820000
set_option maxRecDepth 23826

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
theorem bottom (v : 1≤d) :
    ∃ U V : List (Box d), Double (U++V) ∧ Synced U V ∧
      (U++V).length+2^(d-1)=2*2^d ∧
      ∀ L M : List (Box d), Double (L++M) → Synced L M →
        (U++V).length≤(L++M).length := by
  obtain ⟨U,V,h,e,_,g,_⟩ := optimum (by decide : 0<1) v
  refine ⟨U,V,h,e,g,?_⟩
  intro L M t j
  have a := OleariaMain.size t j
  have z : 2^(d-1)*2=2^d := by rw [←Nat.pow_succ,show (d-1).succ=d by omega]
  omega

end Ternary.PrimulaBottom
