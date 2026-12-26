import Ternary.NightjarRemoval

/-! Small signed amplitudes, divisibility by four, and the obligatory doubled side. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

def low (z : Int) : Nat := if z = 1 ∨ z = 2 then 1 else 0

theorem low_le (z : Int) : low z ≤ pos z := by
  unfold low pos
  split <;> split <;> omega

theorem binary (r : Point d) (m : Word Bool d) (b : Box d) :
    (-2 ≤ raw r b m ∧ raw r b m ≤ 2) ∨ raw r b m % 4 = 0 := by
  induction d with
  | zero => exact Or.inl (show -2 ≤ (1:Int) ∧ (1:Int) ≤ 2 by decide)
  | succ d ih =>
    have g := ih r.2 m.2 b.2
    have e : cell r.1 b.1 m.1 = 0 ∨ cell r.1 b.1 m.1 = 1 ∨
        cell r.1 b.1 m.1 = -1 ∨ cell r.1 b.1 m.1 = 2 := by
      have t := structure_cell r.1 b.1
      cases m.1 <;> split at t <;> omega
    rw [raw_cons]
    rcases e with e|e|e|e <;> rw [e] <;> omega

theorem bid_binary (r : Point d) (m : Word Bool d) (a : Item d) :
    (-2 ≤ bid r m a ∧ bid r m a ≤ 2) ∨ bid r m a % 4 = 0 := by
  have := binary r m a.1
  unfold bid price
  split <;> omega

theorem residue (L : List (Item d)) (r : Point d) (m : Word Bool d)
    (p : total L (fun b => pos (bid r m b)) = 0)
    (q : total L (fun b => low (-bid r m b)) = 0) : zsum L (bid r m) % 4 = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [total_cons] at p q
    have e := ih (by omega) (by omega)
    have y := bid_binary r m b
    rw [zsum_cons]
    unfold pos at p
    unfold low at q
    split at p <;> split at q <;> omega

theorem bridge_axis (b : Box d) (p : raw r b m = 2 ∨ raw r b m = -2) :
    ∃ i, axis m i = true ∧ axis b i = .omitOne (axis r i) := by
  induction d with
  | zero =>
    change (1:Int) = 2 ∨ (1:Int) = -2 at p
    omega
  | succ d ih =>
    by_cases e : cell r.1 b.1 m.1 = 2
    · exact ⟨0,(simple_sides _ _ _).2 (show 1 < cell r.1 b.1 m.1 by omega)⟩
    have h : cell r.1 b.1 m.1 = 0 ∨ cell r.1 b.1 m.1 = 1 ∨
        cell r.1 b.1 m.1 = -1 := by
      have t := structure_cell r.1 b.1
      cases j : m.1 <;> rw [j] at e <;> split at t <;> omega
    rw [raw_cons] at p
    have g : raw r.2 b.2 m.2 = 2 ∨ raw r.2 b.2 m.2 = -2 := by
      rcases h with h|h|h <;> rw [h] at p <;> omega
    obtain ⟨i,u,v⟩ := ih b.2 g
    exact ⟨i.succ,u,v⟩

end Ternary.Nightjar
