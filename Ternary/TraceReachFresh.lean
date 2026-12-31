import Ternary.TraceMarkerCriterion

/-! When one new reading increases the observation rank. -/
namespace Ternary.TraceReach
open Cycle Lift
set_option maxHeartbeats 10590000
set_option maxRecDepth 10596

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
def Fresh (w : ι → Pt n) (B : List (Pt n)) (x : Pt n) :=
  ∃ i j, Hit (w i) x ∧ Hit (w j) x ∧ ¬Reach w B i j

theorem fresh (d : Thin w) (h : All L) :
    Fresh w B x ↔ ∃ F, Space w B F ∧ F x=true := by
  constructor
  · rintro ⟨i,j,b,c,k⟩
    exact TraceMarker.existsBit d h b c k
  rintro ⟨F,u,t⟩
  obtain ⟨i,j,k,b,c⟩ := u.2.1 x t
  refine ⟨i,j,b,c,?_⟩
  intro e
  rw [TracePathway.linked d h u b c k e] at t
  contradiction

theorem newSite (q : Fresh w B x) : x∉B := by
  obtain ⟨i,j,b,c,k⟩ := q
  exact fun t => k (.edge t b c)

end Ternary.TraceReach
