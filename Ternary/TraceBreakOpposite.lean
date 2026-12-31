import Ternary.TraceChordCases

/-! Complementing all bits preserves the value on double points. -/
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
def opposite (u : ι → Bool) (i : ι) := !(u i)

theorem same (d : Thin w) (h : All L) (m : Twice w x) (u : ι → Bool) :
    value w (opposite u) L x=value w u L x := by
  obtain ⟨i,j,z,b,c⟩ := m
  rw [TraceChord.double d h z b c,TraceChord.double d h z b c]
  exact (show ∀ a b : Bool, ((!a) ^^ (!b))=(a ^^ b) by decide) _ _

theorem atDouble (d : Thin w) (p : Even F) (s : Inside w F)
    (h : All L) (m : Twice w x) (r : ι) :
    value w (color w F r) L x=F x := by
  obtain ⟨i,j,z,b,c⟩ := m
  rw [TraceChord.double d h z b c]
  exact TraceFace.recover d p s z b c r

end Ternary.TraceBreak
