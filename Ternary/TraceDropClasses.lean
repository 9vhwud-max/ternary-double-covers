import Ternary.TraceGrowthSelection

/-! Selecting a spanning forest preserves exactly the connected components. -/
namespace Ternary.TraceDrop
open Cycle Lift
set_option maxHeartbeats 10670000
set_option maxRecDepth 10676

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
open TraceGrowth (Spanning)
theorem graph (d : Thin w) (h : All L) (q : Spanning w Y Z B) (i j : ι) :
    Reach w (B++Y) i j ↔ Reach w (Z++Y) i j := by
  by_cases e : i=j
  · subst i; exact ⟨fun _ => .loop j,fun _ => .loop j⟩
  rw [←TraceMarker.criterion d h (TraceBasis.own w j i) (TraceBasis.root w j i) e,
    ←TraceMarker.criterion d h (TraceBasis.own w j i) (TraceBasis.root w j i) e]
  exact ⟨fun p F z => p F ((TraceGrowth.same q).mpr z),
    fun p F z => p F ((TraceGrowth.same q).mp z)⟩

theorem add (d : Thin w) (h : All L)
    (q : Spanning w Y Z B) (a : Basis w Y D) :
    Basis w (Z++Y) (B++D) := by
  obtain ⟨_,f,_⟩ := TraceRooted.freshStep d h a q.1
  refine ⟨?_,f,?_⟩
  · intro x u
    rcases List.mem_append.mp u with m|m
    · exact Or.inr (List.mem_append.mpr (Or.inl (q.2.1 x m)))
    exact (a.1 x m).imp id (fun t => List.mem_append.mpr (Or.inr t))
  intro F p k
  exact ((TraceGrowth.same q).mp ((TraceForest.eqv a.1 a.2.2 p).mp k)).2

end Ternary.TraceDrop
