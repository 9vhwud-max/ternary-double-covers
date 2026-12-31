import Ternary.TraceGraphLabels

/-! Even fields vanishing outside the double locus and on extra readings. -/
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
def Space (w : ι → Pt n) (B : List (Pt n)) (F : Pt n → Bool) :=
  Even F ∧ Inside w F ∧ Null B F

theorem span (d : Thin w) (h : All L) :
    Space w B F ↔ ∃ u, Allowed w u ∧ Flat w B u ∧ value w u L=F := by
  constructor
  · rintro ⟨p,s,t⟩
    obtain ⟨u,a,rfl⟩ := (TraceLabel.span d h).mp ⟨p,s⟩
    exact ⟨u,a,TraceGraph.flat d h a t,rfl⟩
  rintro ⟨u,a,z,rfl⟩
  exact ⟨TraceDefect.even _ _ _,TraceLabel.sufficient h a,TraceGraph.null d h a z⟩

theorem linked (d : Thin w) (h : All L) (v : Space w B F)
    (b : Hit (w i) x) (c : Hit (w j) x) (k : i≠j) (a : Reach w B i j) :
    F x=false := by
  obtain ⟨u,_,q,rfl⟩ := (span d h).mp v
  rw [TraceChord.double d h k b c,q a]
  simp

end Ternary.TracePathway
