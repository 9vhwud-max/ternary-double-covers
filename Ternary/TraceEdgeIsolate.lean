import Ternary.TraceRingFull

/-! A pair box singling out a prescribed grid point. -/
namespace Ternary.TraceEdge
open Cycle Lift
set_option maxHeartbeats 10390000
set_option maxRecDepth 10396

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
open TraceShell (grow grid cube)
open TraceRing (Binary inside)
def flip (v : Fin 3) : Fin 3 := if v=0 then 1 else 0

def hole (x : Pt n) : Pt n := fun i => flip (x i)

theorem picks (x : Pt n) : Hit (hole x) x := by
  intro i
  exact (show ∀ v : Fin 3, v≠flip v by decide) (x i)

theorem only (b : Binary x) (z : Binary y) (h : Hit (hole x) y) : y=x := by
  funext i
  exact (show ∀ a b : Fin 3, a≠2 → b≠2 → b≠flip a → b=a by decide)
    _ _ (b i) (z i) (h i)

end Ternary.TraceEdge
