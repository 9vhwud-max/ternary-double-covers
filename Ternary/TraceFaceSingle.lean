import Ternary.TraceFaceRoot

/-! Single points and occurrences having no single point. -/
namespace Ternary.TraceFace
open Cycle Lift
set_option maxHeartbeats 10250000
set_option maxRecDepth 10256

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
def Solo (w : ι → Pt n) (i : ι) (x : Pt n) := Hit (w i) x ∧ ¬Twice w x

def Sealed (w : ι → Pt n) (i : ι) := ∀ x, Hit (w i) x → Twice w x

theorem single (h : ¬Sealed w i) : ∃ x, Solo w i x := by
  apply Classical.byContradiction
  intro k
  exact h (fun x m => Classical.byContradiction fun t => k ⟨x,m,t⟩)

theorem unique (b : Solo w i x) (c : Hit (w j) x) : i=j :=
  Classical.byContradiction fun t => b.2 ⟨i,j,t,b.1,c⟩

theorem zero (p : Inside w F) (s : ¬Twice w x) : F x=false := by
  cases t : F x with
  | false => rfl
  | true => exact False.elim (s (p x t))

end Ternary.TraceFace
