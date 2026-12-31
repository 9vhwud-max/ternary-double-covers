import Ternary.TracePathwaySpace

/-! The indicator of a component away from the chosen root. -/
namespace Ternary.TracePathway
open Cycle Lift
set_option maxHeartbeats 10570000
set_option maxRecDepth 10576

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
theorem fromRoot (m : Anchor w r) (v : ¬Sealed w i) : Reach w B i r := by
  rcases m with h|h
  · exact False.elim (v (h i))
  exact .loose v h

theorem away (m : Anchor w r) (k : ¬Reach w B i r) : Sealed w i :=
  Classical.byContradiction fun e => k (fromRoot m e)

open Classical in
noncomputable def mark (w : ι → Pt n) (B : List (Pt n)) (i j : ι) : Bool :=
  decide (Reach w B i j)

theorem flat (w : ι → Pt n) (B : List (Pt n)) (i : ι) :
    Flat w B (mark w B i) := by
  intro j k p
  have t : Reach w B i j ↔ Reach w B i k :=
    ⟨fun q => .join q p,fun q => .join q (.rev p)⟩
  simp [mark,t]

theorem allowed (m : Anchor w r) (k : ¬Reach w B i r) :
    Allowed w (mark w B i) := by
  intro j a
  have v : ¬Reach w B i j := fun b => k (.join b (fromRoot m a))
  simp [mark,v]

end Ternary.TracePathway
