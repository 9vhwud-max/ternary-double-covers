import Ternary.TraceLabelSpan

/-! A single exposed occurrence fixes the labels uniquely. -/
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
theorem readings (d : Thin w) (h : All L) (e : value w u L=value w v L)
    (i j : ι) : (u i ^^ u j)=(v i ^^ v j) := by
  by_cases z : i=j
  · subst j; simp
  have b := TraceCross.left (w i) (w j) (w i)
  have c := TraceCross.right (w i) (w j) (w i)
  have q := congrFun e (TraceCross.joint (w i) (w j) (w i))
  rw [TraceChord.double d h z b c,TraceChord.double d h z b c] at q
  exact q

theorem agree (d : Thin w) (h : All L) (e : value w u L=value w v L)
    (t : u r=v r) : u=v := by
  funext i
  have j := readings d h e i r
  rw [t] at j
  exact (show ∀ a b c : Bool, (a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ j

theorem unique (d : Thin w) (h : All L) (e : value w u L=value w v L)
    (m : Allowed w u) (q : Allowed w v) (t : ¬Sealed w r) : u=v :=
  agree d h e ((m r t).trans (q r t).symm)

end Ternary.TraceCut
