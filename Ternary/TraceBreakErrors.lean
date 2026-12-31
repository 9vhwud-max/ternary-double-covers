import Ternary.TraceBreakOpposite

/-! At every point at least one of the two proposals is correct. -/
namespace Ternary.TraceBreak
open Cycle Lift
set_option maxHeartbeats 10290000
set_option maxRecDepth 10296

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
theorem either (d : Thin w) (p : Even F) (s : Inside w F)
    (h : All L) (r : ι) (x : Pt n) :
    value w (color w F r) L x=F x ∨
      value w (opposite (color w F r)) L x=F x := by
  by_cases m : Twice w x
  · exact Or.inl (atDouble d p s h m r)
  rw [TraceFace.zero s m]
  by_cases a : ∃ i, Hit (w i) x
  · obtain ⟨i,b⟩ := a
    have y : Solo w i x := ⟨b,m⟩
    rw [TraceChord.single h y,TraceChord.single h y]
    exact (show ∀ b : Bool, b=false ∨ (!b)=false by decide) _
  exact Or.inl (TraceChord.void a)

theorem disjoint (d : Thin w) (p : Even F) (s : Inside w F)
    (h : All L) (r : ι) (x : Pt n) :
    ¬((value w (color w F r) L x ^^ F x)=true ∧
      (value w (opposite (color w F r)) L x ^^ F x)=true) := by
  rcases either d p s h r x with a|a <;> simp [a]

end Ternary.TraceBreak
