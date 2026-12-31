import Ternary.TraceMarkerBit

/-! All prediction dependencies on the double locus are paths. -/
namespace Ternary.TraceMarker
open Cycle Lift
set_option maxHeartbeats 10580000
set_option maxRecDepth 10586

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
theorem existsBit (d : Thin w) (h : All L)
    (b : Hit (w i) x) (c : Hit (w j) x) (a : ¬Reach w B i j) :
    ∃ F, Space w B F ∧ F x=true := by
  obtain ⟨r,m⟩ := TraceEven.select w i
  by_cases q : Reach w B i r
  · have k : ¬Reach w B j r := fun t => a (.join q (.rev t))
    exact ⟨_,valid d h m k,separates d h c b (fun t => a (.rev t))⟩
  exact ⟨_,valid d h m q,separates d h b c a⟩

theorem criterion (d : Thin w) (h : All L)
    (b : Hit (w i) x) (c : Hit (w j) x) (k : i≠j) :
    (∀ F, Space w B F → F x=false) ↔ Reach w B i j := by
  constructor
  · intro s
    apply Classical.byContradiction
    intro v
    obtain ⟨F,p,q⟩ := existsBit d h b c v
    rw [s F p] at q
    contradiction
  exact fun a _ v => TracePathway.linked d h v b c k a

end Ternary.TraceMarker
