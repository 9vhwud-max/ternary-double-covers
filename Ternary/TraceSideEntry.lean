import Ternary.TraceSealShrink

/-! A nonzero adjacent value brings a new occurrence. -/
namespace Ternary.TraceSide
open Cycle Lift
set_option maxHeartbeats 10210000
set_option maxRecDepth 10216

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
theorem added (d : Thin w) (p : Inside w F) (u : i≠j)
    (a : Hit (w i) x) (b : Hit (w j) x)
    (z : w j t≠w i t) (m : F (TraceLine.set x t (w j t))=true) :
    ∃ l, w l t=x t ∧ ∀ o, o≠t → x o≠w l o := by
  obtain ⟨l,q,r⟩ := TraceBand.another p (TraceLine.turn a z) m
  have s : w j t≠w l t := by simpa using r t
  have h : l≠j := by intro h; subst l; exact s rfl
  refine ⟨l,TraceBand.atMost d u a b (Ne.symm q) h r,?_⟩
  intro o e
  have e' := r o
  rw [there e] at e'
  exact e'

end Ternary.TraceSide
