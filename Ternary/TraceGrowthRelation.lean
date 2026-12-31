import Ternary.TraceJointGrid

/-! A relative forest is precisely a free list for the relative fields. -/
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
theorem relative : Space w (B++Y) F ↔ Space w Y F ∧ Null B F := by
  constructor
  · rintro ⟨p,s,t⟩
    exact ⟨⟨p,s,fun x m => t x (List.mem_append.mpr (Or.inr m))⟩,
      fun x m => t x (List.mem_append.mpr (Or.inl m))⟩
  rintro ⟨⟨p,s,t⟩,u⟩
  exact ⟨p,s,TraceLone.append u t⟩

theorem free (d : Thin w) (h : All L) :
    Free (Space w Y) B ↔ Forest w Y B := by
  induction B with
  | nil => exact Iff.rfl
  | cons x B ih =>
    rw [Free,Forest,TraceReach.fresh d h,ih]
    constructor
    · rintro ⟨⟨f,p,q,m⟩,a⟩
      exact ⟨⟨f,relative.mpr ⟨p,m⟩,q⟩,a⟩
    rintro ⟨⟨f,p,q⟩,a⟩
    obtain ⟨t,m⟩ := relative.mp p
    exact ⟨⟨f,t,q,m⟩,a⟩

end Ternary.TraceGrowth
