import Ternary.TraceForestReadings

/-! A graphic independence test after full exterior observations. -/
namespace Ternary.TraceForest
open Cycle Lift
set_option maxHeartbeats 10600000
set_option maxRecDepth 10606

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
theorem forest (d : Thin w) (h : All L) (a : Sample w Y D) (t : Resolves w Y D) :
    Free Even (B++D) ↔ Forest w Y B ∧ Free Even D := by
  induction B with
  | nil => simp [Forest]
  | cons x B ih =>
    rw [List.cons_append,Free,Forest,TraceReach.fresh d h,ih,and_assoc]
    constructor
    · rintro ⟨⟨f,p,u,k⟩,q⟩
      exact ⟨⟨f,(eqv a t p).mp k,u⟩,q⟩
    rintro ⟨⟨f,v,u⟩,q⟩
    exact ⟨⟨f,v.1,u,(eqv a t v.1).mpr v⟩,q⟩

end Ternary.TraceForest
