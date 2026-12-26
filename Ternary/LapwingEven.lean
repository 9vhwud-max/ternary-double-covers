import Ternary.LapwingRegular

/-! Overlapping translates are identical, otherwise the thin branch survives. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem identical (q : G n → Nat) (p : Regular q) (u v a : G n)
    (h : 0 < q (op a u)) (k : 0 < q (op a v)) (z : G n) :
    q (op z u) = q (op z v) := by
  have e := diagonal q p u v a a (op z a) h k
  rw [undo] at e
  exact e

theorem separate (q : G n → Nat) (p : Regular q) (u v a : G n)
    (thin : Thin q) (h : 0 < q a) (k : q (op (op a u) v) = 0) :
    Thin (rise q u v) := by
  intro b
  unfold rise
  by_cases l : 0 < q (op b u)
  · by_cases r : 0 < q (op b v)
    · have t := identical q p u v b l r (op a u)
      rw [undo,k] at t
      omega
    · have := thin (op b u)
      omega
  · have := thin (op b v)
    omega

theorem dichotomy (q : G n → Nat) (p : Regular q) (u v : G n)
    (h : Thin q ∨ ∀ b, q b % 2 = 0) :
    Thin (rise q u v) ∨ ∀ b, rise q u v b % 2 = 0 := by
  rcases h with t|t
  · by_cases c : ∃ a, 0 < q (op a u) ∧ 0 < q (op a v)
    · obtain ⟨a,l,r⟩ := c
      right
      intro b
      unfold rise
      rw [identical q p u v a l r b]
      omega
    · left
      intro b
      have l := t (op b u)
      have r := t (op b v)
      have e : ¬(0 < q (op b u) ∧ 0 < q (op b v)) := fun h => c ⟨b,h⟩
      unfold rise
      omega
  · right
    intro b
    have := t (op b u)
    have := t (op b v)
    unfold rise
    omega

theorem rise_sum (q : G n → Nat) (u v : G n) :
    total (group n) (rise q u v) = total (group n) q + total (group n) q := by
  unfold rise
  rw [total_plus,shift_sum,shift_sum]

end Ternary.Lapwing
