import Ternary.TraceGraphEdges

/-! Null readings inside a double locus are one equality per edge. -/
namespace Ternary.TraceGraph
open Cycle Lift
set_option maxHeartbeats 10560000
set_option maxRecDepth 10566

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
theorem flat (d : Thin w) (h : All L) (a : Allowed w u)
    (v : Null B (value w u L)) : Flat w B u := by
  intro i j c
  induction c with
  | loop => rfl
  | loose p q => exact (a _ p).trans (a _ q).symm
  | @edge i j x z g m =>
    by_cases k : i=j
    · rw [k]
    have e := v x z
    rw [TraceChord.double d h k g m] at e
    exact (show ∀ x y : Bool, (x ^^ y)=false → x=y by decide) _ _ e
  | rev _ ih => exact ih.symm
  | join _ _ p q => exact p.trans q

theorem null (d : Thin w) (h : All L) (a : Allowed w u)
    (t : Flat w B u) : Null B (value w u L) := by
  intro x z
  by_cases v : Twice w x
  · obtain ⟨i,j,e,b,c⟩ := v
    rw [TraceChord.double d h e b c,t (.edge z b c)]
    simp
  exact TraceFace.zero (TraceLabel.sufficient h a) v

end Ternary.TraceGraph
