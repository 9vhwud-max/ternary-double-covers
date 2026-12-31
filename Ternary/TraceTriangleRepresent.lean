import Ternary.TraceTriangleDichotomy

/-! One global binary weighting realizes the entire field. -/
namespace Ternary.TraceTriangle
open Cycle Lift
set_option maxHeartbeats 10300000
set_option maxRecDepth 10306

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
open TraceSplit (cell)
open TraceDefect (value All)
open TraceBreak (opposite)
theorem colorChoice (d : Thin w) (p : Even F) (s : Inside w F)
    (h : All L) (r : ι) :
    value w (color w F r) L=F ∨ value w (opposite (color w F r)) L=F :=
  choose p (TraceDefect.even _ _ _) (TraceDefect.even _ _ _)
    (TraceBreak.disjoint d p s h r)

theorem represent (d : Thin w) (p : Even F) (s : Inside w F)
    (h : All L) : ∃ u, value w u L=F := by
  by_cases v : ∃ r : ι, True
  · obtain ⟨r,_⟩ := v
    rcases colorChoice d p s h r with a|a <;> exact ⟨_,a⟩
  refine ⟨fun _ => false,?_⟩
  funext x
  have a : ¬∃ i, Hit (w i) x := by rintro ⟨i,_⟩; exact v ⟨i,trivial⟩
  have z : ¬Twice w x := by rintro ⟨i,_⟩; exact v ⟨i,trivial⟩
  exact (TraceChord.void a).trans (TraceFace.zero s z).symm

end Ternary.TraceTriangle
