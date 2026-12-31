import Ternary.TraceTriangleRepresent

/-! Allowed labels are precisely those vanishing on unsealed occurrences. -/
namespace Ternary.TraceLabel
open Cycle Lift
set_option maxHeartbeats 10310000
set_option maxRecDepth 10316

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
def Allowed (w : ι → Pt n) (u : ι → Bool) :=
  ∀ i, ¬Sealed w i → u i=false

theorem only (h : All L) (s : Inside w (value w u L)) : Allowed w u := by
  intro i e
  obtain ⟨x,b⟩ := TraceFace.single e
  exact (TraceChord.single h b u).symm.trans (TraceFace.zero s b.2)

theorem sufficient (h : All L) (a : Allowed w u) :
    Inside w (value w u L) := by
  intro x m
  apply Classical.byContradiction
  intro t
  by_cases p : ∃ i, Hit (w i) x
  · obtain ⟨i,b⟩ := p
    have z := a i (fun e => t (e x b))
    have y : Solo w i x := ⟨b,t⟩
    rw [TraceChord.single h y,z] at m
    contradiction
  rw [TraceChord.void p] at m
  contradiction

end Ternary.TraceLabel
