import Ternary.CedarjayWitness

/-! The elementary obstruction to a missing matching on three rows. -/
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

abbrev Relation := Hue → Hue → Prop

def Thin (E : Relation) : Prop :=
  (∀ x, ∃ y, ¬E x y) ∧ (∀ y, ∃ x, ¬E x y)

def Avoid (E : Relation) : Prop :=
  ∃ p : Limetail.Match, distinct p ∧ ∀ t, ¬E t (banned p t)

def Block (E : Relation) (a b : Hue) :=
  ∀ x y, x≠a → y≠b → E x y

/-- Rows, columns, the six permutations, and the nine choices of a square. -/
theorem hall (a b c d e f g h i : Prop)
    (r0 : ¬(a ∧ b ∧ c)) (r1 : ¬(d ∧ e ∧ f)) (r2 : ¬(g ∧ h ∧ i))
    (c0 : ¬(a ∧ d ∧ g)) (c1 : ¬(b ∧ e ∧ h)) (c2 : ¬(c ∧ f ∧ i))
    (p0 : a ∨ e ∨ i) (p1 : a ∨ f ∨ h) (p2 : b ∨ d ∨ i)
    (p3 : b ∨ f ∨ g) (p4 : c ∨ d ∨ h) (p5 : c ∨ e ∨ g)
    (s00 : ¬(e ∧ f ∧ h ∧ i)) (s01 : ¬(d ∧ f ∧ g ∧ i)) (s02 : ¬(d ∧ e ∧ g ∧ h))
    (s10 : ¬(b ∧ c ∧ h ∧ i)) (s11 : ¬(a ∧ c ∧ g ∧ i)) (s12 : ¬(a ∧ b ∧ g ∧ h))
    (s20 : ¬(b ∧ c ∧ e ∧ f)) (s21 : ¬(a ∧ c ∧ d ∧ f)) (s22 : ¬(a ∧ b ∧ d ∧ e)) :
    False := by
  grind

theorem misses {E : Relation} (t : Thin E) (x : Hue) :
    ¬(E x 0 ∧ E x 1 ∧ E x 2) := by
  obtain ⟨y,n⟩ := t.1 x
  rcases Woodjay.letters y with rfl|rfl|rfl <;> grind

theorem intersects {E : Relation} (n : ¬Avoid E) (x y z : Hue)
    (p : distinct (x,y,z)) : E 0 x ∨ E 1 y ∨ E 2 z := by
  apply Classical.byContradiction
  intro h
  apply n
  refine ⟨(x,y,z),p,?_⟩
  intro l
  rcases Woodjay.letters l with rfl|rfl|rfl
  · exact fun e => h (.inl e)
  · exact fun e => h (.inr (.inl e))
  · exact fun e => h (.inr (.inr e))

end Ternary.Clayjay
