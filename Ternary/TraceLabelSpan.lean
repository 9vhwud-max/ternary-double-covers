import Ternary.TraceLabelAllowed

/-! A line-even function supported on the double locus is a sum of sealed boxes. -/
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
theorem span (d : Thin w) (h : All L) :
    Even F ∧ Inside w F ↔ ∃ u, Allowed w u ∧ value w u L=F := by
  constructor
  · rintro ⟨p,s⟩
    obtain ⟨u,m⟩ := TraceTriangle.represent d p s h
    exact ⟨u,only h (by rw [m]; exact s),m⟩
  rintro ⟨u,a,rfl⟩
  exact ⟨TraceDefect.even _ _ _,sufficient h a⟩

theorem absent (d : Thin w) (h : All L) (p : Even F) (s : Inside w F)
    (e : ∀ i, ¬Sealed w i) (x : Pt n) : F x=false := by
  obtain ⟨u,a,rfl⟩ := (span d h).mp ⟨p,s⟩
  by_cases t : Twice w x
  · obtain ⟨i,j,z,b,c⟩ := t
    rw [TraceChord.double d h z b c,a i (e i),a j (e j)]
    rfl
  exact TraceFace.zero s t

end Ternary.TraceLabel
