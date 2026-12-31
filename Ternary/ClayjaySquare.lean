import Ternary.ClayjayHall

/-! An observed square when neither rows nor columns are full. -/
namespace Ternary.Clayjay
open Cycle Lift
set_option maxHeartbeats 7560000
set_option maxRecDepth 7566

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}

def both (a u v : Hue) := ∀ x : Hue, x≠a → x=u ∨ x=v

theorem ruleOut {E : Relation} (n : ¬∃ a b, Block E a b)
    {a b u v x y : Hue} (p : both a u v) (q : both b x y) :
    ¬(E u x ∧ E u y ∧ E v x ∧ E v y) := by
  rintro ⟨w,s,t,r⟩
  apply n
  refine ⟨a,b,?_⟩
  intro m k l g
  rcases p m l with rfl|rfl <;> rcases q k g with rfl|rfl <;> assumption

theorem alternative {E : Relation} (t : Thin E) : Avoid E ∨ ∃ a b, Block E a b := by
  by_cases n : Avoid E
  · exact Or.inl n
  apply Or.inr
  apply Classical.byContradiction
  intro s
  have c : Thin (fun x y => E y x) := ⟨t.2,t.1⟩
  have u : both 0 1 2 := by unfold both; decide
  have v : both 1 0 2 := by unfold both; decide
  have w : both 2 0 1 := by unfold both; decide
  exact hall (E 0 0) (E 0 1) (E 0 2) (E 1 0) (E 1 1) (E 1 2) (E 2 0) (E 2 1) (E 2 2)
    (misses t 0) (misses t 1) (misses t 2) (misses c 0) (misses c 1) (misses c 2)
    (intersects n 0 1 2 (by unfold distinct;decide)) (intersects n 0 2 1 (by unfold distinct;decide))
    (intersects n 1 0 2 (by unfold distinct;decide)) (intersects n 1 2 0 (by unfold distinct;decide))
    (intersects n 2 0 1 (by unfold distinct;decide)) (intersects n 2 1 0 (by unfold distinct;decide))
    (ruleOut s u u) (ruleOut s u v) (ruleOut s u w)
    (ruleOut s v u) (ruleOut s v v) (ruleOut s v w)
    (ruleOut s w u) (ruleOut s w v) (ruleOut s w w)

end Ternary.Clayjay
