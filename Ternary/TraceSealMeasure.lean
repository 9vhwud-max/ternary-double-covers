import Ternary.TracePathLinks

/-! Counting the axes seeing all three omissions. -/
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
def Tri (w : ι → Pt n) (i j k : ι) (t : Fin n) :=
  Apart (w i t) (w j t) (w k t)

noncomputable def size (w : ι → Pt n) (i j k : ι) := TraceTurn.count (Tri w i j k)

theorem rotate (w : ι → Pt n) (i j k : ι) :
    size w i j k=size w j k i := by
  have e : Tri w i j k=Tri w j k i := by
    funext t
    apply propext
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨c,Ne.symm a,Ne.symm b⟩
    rintro ⟨a,b,c⟩; exact ⟨Ne.symm b,Ne.symm c,a⟩
  rw [size,e]
  rfl

theorem miss (x : Pt n) (b : Hit (w i) x) (c : Hit (w j) x) (z : Hit (w k) x) :
    ∀ t, ¬Tri w i j k t := fun t => TraceCross.noThird (b t) (c t) (z t)

end Ternary.TraceSeal
