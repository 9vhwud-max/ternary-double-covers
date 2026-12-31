import Ternary.TraceAddedExtrema

/-! The full-rank condition is connectivity of the observation graph. -/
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
def Joins (w : ι → Pt n) (Y : List (Pt n)) := ∀ i j, Reach w Y i j

theorem full (d : Thin w) (h : All L) :
    Joins w Y ↔ Total Even (TraceSpan.exterior w++Y) := by
  constructor
  · intro z F p q x
    have t : Space w Y F := ⟨p,TraceSpan.reads w F p
        (fun y m => q y (List.mem_append.mpr (Or.inl m))),
        fun y m => q y (List.mem_append.mpr (Or.inr m))⟩
    by_cases v : Twice w x
    · obtain ⟨i,j,k,b,c⟩ := v
      exact TracePathway.linked d h t b c k (z i j)
    exact TraceFace.zero t.2.1 v
  intro t i j
  apply Classical.byContradiction
  intro v
  obtain ⟨F,p,a⟩ := TraceMarker.existsBit d h (TraceBasis.own w j i)
    (TraceBasis.root w j i) v
  have z := t F p.1 (TraceLone.append
    (fun _ m => TraceFace.zero p.2.1 (TraceSpan.which.mp m)) p.2.2) (site w j i)
  rw [z] at a
  contradiction

end Ternary.TraceJoint
