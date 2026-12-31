import Ternary.TraceClassChart

/-! Joining every remaining component to the root completes the data. -/
namespace Ternary.TraceChart
open Cycle Lift
set_option maxHeartbeats 10630000
set_option maxRecDepth 10636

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
theorem same (d : Thin w) (h : All L) (c : Chart w Y r C)
    (t : Null (C.map (site w r)) (value w u L)) (v : Flat w Y u) (i : ι) :
    u i=u r := by
  refine TraceClass.determine c v ?_ i
  intro j a
  have q : j≠r := fun z => c.1.1 j a (by rw [z]; exact .loop r)
  have e := t _ (List.mem_map.mpr ⟨j,a,rfl⟩)
  rw [TraceChord.double d h q (TraceBasis.own _ _ _) (TraceBasis.root _ _ _)] at e
  exact (show ∀ x y : Bool, (x ^^ y)=false → x=y by decide) _ _ e

theorem total (d : Thin w) (h : All L) (c : Chart w Y r C)
    (t : Resolves w Y D) : Total Even (C.map (site w r)++D) := by
  intro F p q x
  have m := TraceForest.front t p (fun y v => q y (List.mem_append.mpr (Or.inr v)))
  obtain ⟨u,_,a,rfl⟩ := (TracePathway.span d h).mp m
  have z := same d h c (fun y v => q y (List.mem_append.mpr (Or.inl v))) a
  by_cases s : Twice w x
  · obtain ⟨i,j,k,b,l⟩ := s
    rw [TraceChord.double d h k b l,z i,z j]
    simp
  exact TraceFace.zero m.2.1 s

end Ternary.TraceChart
