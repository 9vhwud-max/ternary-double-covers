import Ternary.TraceCodeRecover

/-! The exact size of a free total set of ternary readings. -/
namespace Ternary.TraceSpan
open Cycle Lift
set_option maxHeartbeats 10410000
set_option maxRecDepth 10416

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
theorem small (a : Free Even B) : B.length≤2^n := by
  rw [←TraceShell.size]
  exact TraceField.compare (TraceCode.linear n) a (TraceCode.gridTotal n)

theorem large (v : Total Even B) : 2^n≤B.length := by
  rw [←TraceShell.size]
  exact TraceField.compare (TraceCode.linear n) (TraceEdge.free n) v

theorem tight (a : Free Even B) (v : Total Even B) : B.length=2^n :=
  Nat.le_antisymm (small a) (large v)

end Ternary.TraceSpan
