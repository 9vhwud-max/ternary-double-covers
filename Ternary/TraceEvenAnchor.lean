import Ternary.TraceCutTwins

/-! Rooting the cut at an exposed box if one exists. -/
namespace Ternary.TraceEven
open Cycle Lift
set_option maxHeartbeats 10330000
set_option maxRecDepth 10336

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
open TraceLabel (Allowed)
def Anchor (w : ι → Pt n) (r : ι) := (∀ i, Sealed w i) ∨ ¬Sealed w r

theorem select (w : ι → Pt n) (i : ι) : ∃ r, Anchor w r := by
  by_cases t : ∀ j, Sealed w j
  · exact ⟨i,Or.inl t⟩
  apply Classical.byContradiction
  intro q
  exact t (fun j => Classical.byContradiction fun m => q ⟨j,Or.inr m⟩)

theorem recover (d : Thin w) (h : All L) (p : Even F) (s : Inside w F)
    (m : Anchor w r) : value w (color w F r) L=F := by
  rcases TraceTriangle.colorChoice d p s h r with e|e
  · exact e
  rcases m with b|b
  · exact (TraceCut.twin d h b _).symm.trans e
  have z := TraceLabel.only (u:=opposite (color w F r)) h (by rw [e]; exact s)
  have v := z r b
  simp [opposite,TraceFace.root] at v

end Ternary.TraceEven
