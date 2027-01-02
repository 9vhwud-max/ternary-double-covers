import Ternary.PrimulaMainBeyond

/-! Complete minimum formula at all depths including zero. -/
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
theorem exact_minimum (d k : Nat) : Best d k := by
  by_cases v : k≤d
  · by_cases p : 0<k
    · have t : saving d k=2^(d-k) := by simp [saving,show max 1 k=k by omega,v]
      unfold Best
      rw [t]
      exact optimum p v
    have a : k=0 := by omega
    subst k
    cases d with
    | zero =>
      obtain ⟨U,V,h,e,l,w⟩ := attain 0 0
      refine ⟨U,V,h,e,l,by simpa [saving] using w,?_⟩
      intro L M t g _
      rw [PrimulaBottom.zero h e,PrimulaBottom.zero t g]
      exact Nat.le_refl _
    | succ d =>
      obtain ⟨U,V,h,e,g,j⟩ := bottom (show 1≤d+1 by omega)
      refine ⟨U,V,h,e,fun _ v => by omega,?_,fun _ _ t z _ => j _ _ t z⟩
      simpa [saving] using g
  exact beyond (Nat.lt_of_not_ge v)

end Ternary.PrimulaMain
