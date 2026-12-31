import Ternary.TraceDropClasses

/-! Its size is the loss in component count. -/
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
theorem balance (d : Thin w) (h : All L) (m : Anchor w r)
    (c : Chart w Y r C) {C' : List ι} (c' : Chart w (Z++Y) r C')
    (q : Spanning w Y Z B) : C'.length+B.length=C.length := by
  obtain ⟨D,s,f,t⟩ := TraceRooted.prune w Y
  have u := TraceAdded.finish d h m c ⟨s,f,t⟩
  have v := TraceAdded.finish d h m c' (add d h q ⟨s,f,t⟩)
  rw [List.length_append] at v
  omega

theorem bound (d : Thin w) (h : All L) (m : Anchor w r)
    (c : Chart w Y r C) (q : Forest w Y B) : B.length≤C.length := by
  obtain ⟨D,s,f,t⟩ := TraceRooted.prune w Y
  have v := TraceAdded.finish d h m c ⟨s,f,t⟩
  have a := TraceSpan.small ((TraceForest.forest d h s t).mpr ⟨q,f⟩)
  rw [List.length_append] at a
  omega

end Ternary.TraceDrop
