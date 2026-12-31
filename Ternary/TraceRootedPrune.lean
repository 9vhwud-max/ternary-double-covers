import Ternary.TraceForestIndependence

/-! A basis for the exterior together with any further set of points. -/
namespace Ternary.TraceRooted
open Cycle Lift
set_option maxHeartbeats 10610000
set_option maxRecDepth 10616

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
theorem prune (w : ι → Pt n) (Y : List (Pt n)) :
    ∃ D, Sample w Y D ∧ Free Even D ∧ Resolves w Y D := by
  obtain ⟨D,f,q,t⟩ := TraceLone.prune Even (TraceSpan.exterior w++Y)
  refine ⟨D,?_,f,?_⟩
  · intro x h
    exact (List.mem_append.mp (q x h)).imp TraceSpan.which.mp id
  intro F p v
  have e := t F p v
  exact ⟨TraceSpan.reads w F p (fun x b => e x (List.mem_append.mpr (Or.inl b))),
    fun x b => e x (List.mem_append.mpr (Or.inr b))⟩

theorem extendRead (a : Sample w Y D) (t : Resolves w Y D) (B : List (Pt n)) :
    Sample w (B++Y) (B++D) ∧ Resolves w (B++Y) (B++D) := by
  refine ⟨?_,fun _ p q => ((TraceForest.eqv a t p).mp q).2⟩
  intro x m
  rcases List.mem_append.mp m with b|b
  · exact Or.inr (List.mem_append.mpr (Or.inl b))
  exact (a x b).imp id (fun e => List.mem_append.mpr (Or.inr e))

end Ternary.TraceRooted
