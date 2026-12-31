import Ternary.TraceMoveActive

/-! Treating each possible orientation of a marked edge. -/
namespace Ternary.TraceGate
open Cycle Lift
set_option maxHeartbeats 10240000
set_option maxRecDepth 10246

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
open TraceMove (Law Below)
theorem distinct (d : Thin w) (p : Even F) (s : Inside w F)
    (u : i≠j) (v : i≠k) (z : j≠k)
    (ih : Below w F (TraceSeal.size w i j k)) : Law w F i j k := by
  by_cases h : link w F i j=true
  · exact TraceMove.active d p s u v z h ih
  rw [TraceSeal.rotate w i j k] at ih
  by_cases r : link w F j k=true
  · exact TraceMove.back d p s (TraceMove.active d p s z (Ne.symm u) (Ne.symm v) r ih)
  rw [TraceSeal.rotate w j k i] at ih
  by_cases t : link w F k i=true
  · exact TraceMove.back d p s (TraceMove.back d p s
      (TraceMove.active d p s (Ne.symm v) (Ne.symm z) u t ih))
  have no : ∀ a : Bool, ¬a=true → a=false := by decide
  rw [Law,TracePath.swap d p s i k,no _ h,no _ t,no _ r]
  rfl

end Ternary.TraceGate
