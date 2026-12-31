import Ternary.TraceTurnDistance

/-! Two nonzero even triples have a common one. -/
namespace Ternary.TraceMeet
open Cycle Lift
set_option maxHeartbeats 10150000
set_option maxRecDepth 10156

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
theorem onLine (p : Even F) (l : F x=true) (t : Fin n) :
    (F (TraceLine.set x t 0)=true ∨ F (TraceLine.set x t 1)=true ∨
      F (TraceLine.set x t 2)=true) ∧
    (F (TraceLine.set x t 0) ^^ F (TraceLine.set x t 1) ^^ F (TraceLine.set x t 2))=false := by
  refine ⟨?_,p x t⟩
  have m : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have v := congrArg F (TraceLine.stay x t)
  rw [l] at v
  rcases m (x t) with h|h|h <;> rw [h] at v <;> simp [v]

theorem meet : ∀ a b c d e f : Bool,
    ((a=true ∨ b=true ∨ c=true) ∧ (a ^^ b ^^ c)=false) →
    ((d=true ∨ e=true ∨ f=true) ∧ (d ^^ e ^^ f)=false) →
    (a=true ∧ d=true) ∨ (b=true ∧ e=true) ∨ (c=true ∧ f=true) := by decide

theorem agree (p : Even F) (q : Even G) (l : F x=true) (r : G y=true)
    (t : Fin n) :
    ∃ i, F (TraceLine.set x t i)=true ∧ G (TraceLine.set y t i)=true := by
  rcases meet _ _ _ _ _ _ (onLine p l t) (onLine q r t) with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  exact ⟨2,h⟩

end Ternary.TraceMeet
