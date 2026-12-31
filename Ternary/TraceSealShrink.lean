import Ternary.TraceSealMeasure

/-! The two smaller triangles lose the chosen coordinate. -/
namespace Ternary.TraceSeal
open Cycle Lift
set_option maxHeartbeats 10200000
set_option maxRecDepth 10206

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
structure Patch (w : ι → Pt n) (i j k l : ι) (t : Fin n) (x : Pt n) : Prop where
  left : Hit (w i) x
  right : Hit (w j) x
  apart : Tri w i j k t
  agrees : w l t=w k t
  almost : ∀ o, o≠t → x o≠w l o
  avoids : ∀ o, ¬Tri w i j k o → x o≠w k o

theorem shrink {r : ι} (v : Patch w i j k l t x) (m : Hit (w r) x) :
    size w r k l<size w i j k := by
  unfold size
  refine TraceTurn.strict (t:=t) ?_ ?_ v.apart
  · intro o h
    by_cases b : Tri w i j k o
    · exact b
    have c : o≠t := by intro a; subst o; exact b v.apart
    exact absurd h (TraceCross.noThird (m o) (v.avoids o b) (v.almost o c))
  intro d
  exact d.2.2 v.agrees.symm

end Ternary.TraceSeal
