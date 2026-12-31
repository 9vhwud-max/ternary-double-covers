import Ternary.TraceGrowthRelation

/-! Extract a spanning forest from the actual supplied readings. -/
namespace Ternary.TraceGrowth
open Cycle Lift
set_option maxHeartbeats 10660000
set_option maxRecDepth 10666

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
open TraceJoint (Joins)
def Spanning (w : ι → Pt n) (Y Z B : List (Pt n)) :=
  Forest w Y B ∧ (∀ x∈B, x∈Z) ∧ TraceLone.Spans (Space w Y) B Z

theorem choose (d : Thin w) (h : All L) (Y Z : List (Pt n)) :
    ∃ B, Spanning w Y Z B := by
  obtain ⟨B,a,q,t⟩ := TraceLone.prune (Space w Y) Z
  exact ⟨B,(free d h).mp a,q,t⟩

theorem same (g : Spanning w Y Z B) :
    Space w (B++Y) F ↔ Space w (Z++Y) F := by
  rw [relative,relative]
  exact ⟨fun ⟨p,t⟩ => ⟨p,g.2.2 _ p t⟩,
    fun ⟨p,t⟩ => ⟨p,fun x m => t x (g.2.1 x m)⟩⟩

end Ternary.TraceGrowth
