import Ternary.TraceMoveJoin

/-! A nonzero edge discharges its triangle by strict descent. -/
namespace Ternary.TraceMove
open Cycle Lift
set_option maxHeartbeats 10230000
set_option maxRecDepth 10236

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
def Below (w : ι → Pt n) (F : Pt n → Bool) (m : Nat) :=
  ∀ i j k, TraceSeal.size w i j k<m → Law w F i j k

theorem active (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (v : i≠k) (z : j≠k) (e : link w F i j=true)
    (ih : Below w F (TraceSeal.size w i j k)) : Law w F i j k := by
  obtain ⟨t,b⟩ := TraceBand.existsCross d u v z
  obtain ⟨l,x,h⟩ := TraceTest.patch d p s u b e
  exact join (TraceTest.edge d p s u h) (ih i k l (TraceSeal.shrink h h.left))
    (ih j k l (TraceSeal.shrink h h.right))

end Ternary.TraceMove
