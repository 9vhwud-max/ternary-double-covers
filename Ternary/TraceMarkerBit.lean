import Ternary.TracePathwayMark

/-! A component label gives an explicit separating field. -/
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
noncomputable def bit (w : ι → Pt n) (B : List (Pt n)) (L : List ι)
    (i : ι) := value w (mark w B i) L

theorem valid (d : Thin w) (h : All L) (m : Anchor w r) (k : ¬Reach w B i r) :
    Space w B (bit w B L i) :=
  (TracePathway.span d h).mpr ⟨_,TracePathway.allowed m k,TracePathway.flat w B i,rfl⟩

theorem markSelf (w : ι → Pt n) (B : List (Pt n)) (i : ι) :
    mark w B i i=true := by simp [mark,Reach.loop]

theorem off (e : ¬Reach w B i j) : mark w B i j=false := by
  simp [mark,e]

theorem separates (d : Thin w) (h : All L)
    (b : Hit (w i) x) (c : Hit (w j) x) (a : ¬Reach w B i j) :
    bit w B L i x=true := by
  have e : i≠j := fun q => a (by rw [q]; exact .loop j)
  rw [bit,TraceChord.double d h e b c,markSelf,off a]
  rfl

end Ternary.TraceMarker
