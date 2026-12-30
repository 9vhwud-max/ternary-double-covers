import Ternary.Lift

/-! The local exchange keeps both binary refinements available. -/
namespace Ternary.Reedtail
open Cycle Lift
set_option maxHeartbeats 6350000
set_option maxRecDepth 6356

variable {d : Nat}

/-- An ordinary box and one doubled neighbour pay exactly for a fork.
    Either branch also extends to a fresh partition of their union. -/
def Fork (a b : Box d) : Prop :=
  ∃ l r l' r' : Box d, ∀ x : Point d,
    hit a x + 2 * hit b x = hit l x + hit r x ∧
    hit a x + hit b x = hit l x + hit l' x ∧
    hit a x + hit b x = hit r x + hit r' x

theorem first (a : Box d) :
    Fork (d:=d+1) (.omitOne 2, a) (.one 2, a) := by
  refine ⟨(.omitOne 0, a), (.omitOne 1, a), (.one 0, a), (.one 1, a), ?_⟩
  intro x
  simp only [hit, Side.hit]
  generalize x.1 = y
  have h : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
  rcases h with rfl | rfl | rfl <;> simp <;> omega

theorem keep {a b : Box d} (s : Side) (h : Fork a b) :
    Fork (d:=d+1) (s,a) (s,b) := by
  obtain ⟨l,r,u,v,e⟩ := h
  refine ⟨(s,l),(s,r),(s,u),(s,v),?_⟩
  intro x
  have ⟨h1,h2,h3⟩ := e x.2
  simp only [hit]
  have hz : s.hit x.1 = 0 ∨ s.hit x.1 = 1 := by
    cases s <;> simp only [Side.hit] <;> split <;> simp
  rcases hz with hz | hz <;> simp [hz] <;> omega

def Linked (L : List (Box d)) : Prop :=
  ∀ (i : Nat) (a b : Box d), L[i]? = some a → L[i+1]? = some b → Fork a b

theorem skip {a : Box d} {L : List (Box d)} (h : Linked (a::L)) :
    Linked L := fun i => h (i+1)

theorem prepend {a b : Box d} {L : List (Box d)}
    (u : Fork a b) (h : Linked (b::L)) : Linked (a::b::L) := by
  intro i c e
  cases i with
  | zero => simp; intro p q; rw [← p,← q]; exact u
  | succ i => exact h i c e

theorem extend {L : List (Box d)} (s : Side) (h : Linked L) :
    Linked (front s L) := by
  intro i c e u v
  let f : Box d → Box (d+1) := fun b => (s,b)
  change (L.map f)[i]? = some c at u
  change (L.map f)[i+1]? = some e at v
  rw [List.getElem?_map] at u v
  cases hj : L[i]? with
  | none => simp [hj] at u
  | some a =>
    cases hk : L[i+1]? with
    | none => simp [hk] at v
    | some b =>
      simp [hj] at u
      simp [hk] at v
      rw [←u,←v]
      exact keep s (h i a b hj hk)

end Ternary.Reedtail
