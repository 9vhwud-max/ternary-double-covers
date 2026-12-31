import Ternary.TraceCutUnique

/-! The complement is the only other possible weighting. -/
namespace Ternary.TraceCut
open Cycle Lift
set_option maxHeartbeats 10320000
set_option maxRecDepth 10326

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
theorem twin (d : Thin w) (h : All L) (a : ∀ i, Sealed w i) (u : ι → Bool) :
    value w (opposite u) L=value w u L := by
  funext x
  by_cases m : ∃ i, Hit (w i) x
  · obtain ⟨i,b⟩ := m
    exact TraceBreak.same d h (a i x b) u
  rw [TraceChord.void m,TraceChord.void m]

theorem onlyTwins (d : Thin w) (h : All L) (e : value w u L=value w v L)
    (r : ι) : u=v ∨ u=opposite v := by
  by_cases b : u r=v r
  · exact Or.inl (agree d h e b)
  right
  funext i
  exact (show ∀ a b c f : Bool, a≠b → (c ^^ a)=(f ^^ b) → c=(!f) by decide)
    _ _ _ _ b (readings d h e i r)

end Ternary.TraceCut
