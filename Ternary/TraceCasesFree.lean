import Ternary.TraceCasesSeparation

/-! Independence of the completed measurements. -/
namespace Ternary.TraceCases
open Cycle Lift
set_option maxHeartbeats 10440000
set_option maxRecDepth 10446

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
open TraceBasis (site keys)
theorem free (d : Thin w) (h : All L) (r : ι)
    (b : Outside w D) (f : Free Even D) :
    Free Even ((keys w r L).map (site w r)++D) :=
  extend d (TraceBasis.distinct h.unique w r) (fun _ p => (TraceBasis.exactKeys h).mp p) b f

theorem upper (d : Thin w) (h : All L) (r : ι)
    (b : Outside w D) (f : Free Even D) :
    (keys w r L).length+D.length≤2^n := by
  simpa only [List.length_append,List.length_map] using TraceSpan.small (free d h r b f)

end Ternary.TraceCases
