import Ternary.TraceMeetIntersection

/-! Choosing a letter in two pairs, avoiding a third omission whenever possible. -/
namespace Ternary.TraceCross
open Cycle Lift
set_option maxHeartbeats 10160000
set_option maxRecDepth 10166

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
def pick (a b c : Fin 3) : Fin 3 :=
  if a≠0 ∧ b≠0 ∧ c≠0 then 0 else
  if a≠1 ∧ b≠1 ∧ c≠1 then 1 else
  if a≠2 ∧ b≠2 ∧ c≠2 then 2 else c

theorem first : ∀ a b c : Fin 3, pick a b c≠a ∧ pick a b c≠b := by decide

theorem across : ∀ a b c : Fin 3,
    pick a b c=c ↔ a≠b ∧ a≠c ∧ b≠c := by decide

theorem two : ∀ a b c d : Fin 3,
    a≠b → a≠d → b≠d → a=c ∨ b=c ∨ c=d := by decide

theorem exclude (p : Apart a b c) {z : Fin 3} (u : z≠a) (v : z≠b) :
    z=c := by
  rcases two a b z c p.1 p.2.1 p.2.2 with t|t|t
  · exact absurd t.symm u
  · exact absurd t.symm v
  exact t

end Ternary.TraceCross
