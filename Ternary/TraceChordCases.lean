import Ternary.TraceChordTwo

/-! Evaluation on each of the three possible multiplicities. -/
namespace Ternary.TraceChord
open Cycle Lift
set_option maxHeartbeats 10280000
set_option maxRecDepth 10286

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
theorem double (d : Thin w) (h : All L) (z : i≠j)
    (b : Hit (w i) x) (c : Hit (w j) x) (u : ι → Bool) :
    value w u L x=(u i ^^ u j) :=
  both d h.unique (h.has i) (h.has j) z b c u

theorem single (h : All L) (b : Solo w i x) (u : ι → Bool) :
    value w u L x=u i :=
  TraceDefect.one h.unique (h.has _) b.1 (fun _ _ t => (TraceFace.unique b t).symm) u

theorem void (m : ¬∃ i, Hit (w i) x) : value w u L x=false :=
  TraceDefect.zero fun i _ j => m ⟨i,j⟩

end Ternary.TraceChord
