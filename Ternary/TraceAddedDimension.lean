import Ternary.TraceChartIndependent

/-! Completing by a forest yields the ambient count. -/
namespace Ternary.TraceAdded
open Cycle Lift
set_option maxHeartbeats 10640000
set_option maxRecDepth 10646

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
theorem finish (d : Thin w) (h : All L) (m : Anchor w r) (c : Chart w Y r C)
    (a : Basis w Y D) : C.length+D.length=2^n := by
  have f := (TraceForest.forest d h a.1 a.2.2).mpr
    ⟨TraceChart.forest d h m c.1,a.2.1⟩
  simpa only [List.length_append,List.length_map] using
    TraceSpan.tight f (TraceChart.total d h c a.2.2)

theorem chartSize (d : Thin w) (h : All L) (m : Anchor w r) (c : Chart w Y r C)
    (a : Sample w Y B) (f : Free Even B) : C.length+B.length≤2^n := by
  obtain ⟨D,s,u,t⟩ := TraceRooted.prune w Y
  have g := TraceRooted.compare a f t
  have z := finish d h m c ⟨s,u,t⟩
  omega

theorem covers (d : Thin w) (h : All L) (c : Chart w Y r C)
    (t : Resolves w Y D) : 2^n≤C.length+D.length := by
  simpa only [List.length_append,List.length_map] using
    TraceSpan.large (TraceChart.total d h c t)

end Ternary.TraceAdded
