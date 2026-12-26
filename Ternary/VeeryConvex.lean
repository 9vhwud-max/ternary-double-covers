import Ternary.VeeryCounts

/-! Convexity on arbitrary sets of axes. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem convex_pick (u : Pick) (h : matchesAt r c = 0) (b : Box d) (t : Nat) :
    2*t*stripHit u r b c 1 ≤ 2*stripHit u r b c 2 + t*(t+1)*stripHit u r b c 0 := by
  unfold stripHit
  induction d generalizing t with
  | zero => simp [run]
  | succ d ih =>
    obtain ⟨e,g⟩ := rest_reg h
    have cap := ih g b.2
    let a := co (gate (u d) r.1 b.1) c.1
    have push (x y z : Nat) (u : 2*t*y ≤ 2*z + t*(t+1)*x) :
        2*t*(a*y) ≤ 2*(a*z)+t*(t+1)*(a*x) := by
      have q := Nat.mul_le_mul_left a u
      grind
    simp only [strip,run]
    rcases gate_good (u d) r.1 b.1 c.1 e with l|l
    · simp only [l,Nat.zero_mul,Nat.add_zero]
      exact push _ _ _ (cap t)
    · simp only [l,← Nat.mul_add]
      cases t with
      | zero => simp
      | succ t => exact push _ _ _ (advance _ _ _ _ (cap t))

theorem all_pick (u : Pick) (r : Point d) (b c : Box d) (t : Nat) :
    2*t*stripHit u r b c 1 ≤
      2*stripHit u r b c 2 + t*(t+1)*stripHit u r b c 0 + 2*t*piece u r b c := by
  rw [piece_eq]
  by_cases g : matchesAt r c = 0
  · exact Nat.le_trans (convex_pick u g b t) (Nat.le_add_right _ _)
  split
  · omega
  · rw [entry u r b c (by omega),(absent r b c).2 (by omega)]; simp

end Ternary.Veery
