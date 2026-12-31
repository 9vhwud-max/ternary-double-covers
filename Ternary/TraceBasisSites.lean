import Ternary.TraceBasisKeys

/-! Explicit point observations recording their root edges. -/
namespace Ternary.TraceBasis
open Cycle Lift
set_option maxHeartbeats 10420000
set_option maxRecDepth 10426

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
def site (w : ι → Pt n) (r i : ι) := TraceCross.joint (w i) (w r) (w i)

theorem own (w : ι → Pt n) (r i : ι) : Hit (w i) (site w r i) :=
  TraceCross.left _ _ _

theorem root (w : ι → Pt n) (r i : ι) : Hit (w r) (site w r i) :=
  TraceCross.right _ _ _

theorem noThird (d : Thin w) (v : j≠r) (e : i≠r) (k : i≠j) :
    ¬Hit (w i) (site w r j) := by
  intro a
  exact (d v (own w r j) (root w r j) a).elim k e

theorem reading (v : i≠r) : color w F r i=F (site w r i) := by
  rw [color,TracePath.link,ite_eq_right v]
  rfl

end Ternary.TraceBasis
