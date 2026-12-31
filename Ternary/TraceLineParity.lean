import Ternary.TraceLinePoints

/-! Boolean line-even functions and their three-letter rule. -/
namespace Ternary.TraceLine
open Cycle Lift
set_option maxHeartbeats 10130000
set_option maxRecDepth 10136

variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
def Even (F : Pt n → Bool) := ∀ (x : Pt n) (t : Fin n),
  (F (set x t 0) ^^ F (set x t 1) ^^ F (set x t 2))=false

theorem reorder : ∀ a b c : Fin 3, ∀ u v w : Bool,
    (a≠b ∧ a≠c ∧ b≠c) → (u ^^ v ^^ w)=false →
    let f := fun j : Fin 3 => if j=0 then u else if j=1 then v else w
    (f a ^^ f b ^^ f c)=false := by decide

theorem every {F : Pt n → Bool} (h : Even F) (x : Pt n) (t : Fin n)
    (s : Apart a b c) :
    (F (set x t a) ^^ F (set x t b) ^^ F (set x t c))=false := by
  have e : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  have v (j : Fin 3) : (if j=0 then F (set x t 0) else if j=1 then F (set x t 1)
      else F (set x t 2))=F (set x t j) := by
    rcases e j with rfl|rfl|rfl <;> rfl
  have z := reorder a b c _ _ _ s (h x t)
  dsimp only at z
  rw [v,v,v] at z
  exact z

end Ternary.TraceLine
