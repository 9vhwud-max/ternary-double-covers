import Ternary.TraceJointConnection

/-! All nonempty even sets force connectivity, including every all-pair box. -/
namespace Ternary.TraceJoint
open Cycle Lift
set_option maxHeartbeats 10650000
set_option maxRecDepth 10656

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceDefect (value)
open TraceLabel (Allowed)
open TraceBasis (site)
variable {u : ι → Bool} {Y Z : List (Pt n)}
open TraceGraph (Reach Flat)
open TracePathway (Space mark)
open TraceReach (Forest Fresh)
open TraceForest (Sample Resolves)
open TraceRooted (Basis)
open TraceClass (Sparse Chart)
theorem meets (d : Thin w) (h : All L) (q : Even F) (b : F x=true)
    (t : ∀ y, F y=true → y∈Y) : Joins w Y := by
  rw [full d h]
  intro G p m y
  cases k : G y with
  | false => rfl
  | true =>
    obtain ⟨z,v,e⟩ := TraceMeet.intersect q p b k
    rw [m z (List.mem_append.mpr (Or.inr (t z v)))] at e
    contradiction

theorem box (d : Thin w) (h : All L) (x : Pt n)
    (v : ∀ y, Hit x y → y∈Y) : Joins w Y := by
  refine meets d h (TraceSplit.even x)
    (TraceSplit.present (TraceCross.left x x x)) ?_
  intro y t
  apply v
  exact Classical.byContradiction fun m => by rw [TraceSplit.vacant m] at t; contradiction

end Ternary.TraceJoint
