import Ternary.WarblerScore

/-! The precise first-order split in each bridge direction. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem away {n j : Nat} (a : Point n) (s t : Box n) (q : n ≤ j) :
    lifts a s t j = false := by
  induction n with
  | zero => rfl
  | succ n hk =>
    rw [lifts,ite_eq_right (by omega : n ≠ j)]
    exact hk _ _ _ (by omega)

theorem restricted (h : matchesAt r c = 0) (b : Box d) (i : Nat) :
    stripHit (single i) r b c 1 = if lifts r b c i then layer r b c 0 else 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    have f := ih g b.2
    have z := at_zero (single i) r.2 b.2 c.2
    unfold stripHit layer at z f ⊢
    simp only [strip,band,run,gate_co,gate_li,z,f,lifts]
    have out (u : d = i) : lifts r.2 b.2 c.2 i = false :=
      away _ _ _ (Nat.le_of_eq u)
    simp only [single,decide_eq_true_eq]
    by_cases u : d = i
    · simp only [ite_eq_left u, out u,Bool.false_eq_true,ite_false,decide_eq_true_eq,
        Nat.mul_zero,Nat.zero_add]
      rcases head_good r.1 b.1 c.1 e with l|l
      · simp [l]
      · rw [l]
        by_cases q : co (localBand r.1 b.1) c.1 = 0 <;> simp [q]
    · simp only [ite_eq_right u,Nat.zero_mul,Nat.add_zero]
      split <;> simp

theorem axis_split (r : Point d) (b c : Box d) (i : Nat) :
    stripHit (single i) r b c 1 =
      (if lifts r b c i then layer r b c 0 else 0) + piece (single i) r b c := by
  rw [piece_eq]
  by_cases e : matchesAt r c = 0
  · simp [e,restricted e b i]
  rw [(absent _ _ _).1 (Nat.pos_of_ne_zero e)]
  by_cases t : matchesAt r c = 1
  · simp [t]
  rw [entry _ r b c (by omega),(absent _ _ _).2 (by omega)]
  simp [t]

end Ternary.Warbler
