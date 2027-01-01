import Ternary.FreesiaPairsForward

/-! A repeated signature pays for an ordered pair of positions. -/
namespace Ternary.FreesiaPairs
open Cycle Lift
set_option maxHeartbeats 17150000
set_option maxRecDepth 17156

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
theorem buy_pair (g : α → α → Nat) (f : α → β) (x : List α) (C : List β)
    (pal : ∀ a ∈ x, f a ∈ C) (many : C.length<x.length)
    (hits : ∀ a ∈ x, ∀ b ∈ x, f a=f b → 0<g a b) :
    1 ≤ forward g x := by
  apply Nat.pos_of_ne_zero
  intro z
  have h := no_pairs g f x hits z
  have sub : x.map f ⊆ C := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact pal _ ha
  have := h.length_le_of_subset sub
  rw [List.length_map] at this
  omega

theorem constant_pair (x : List α) (n : Nat) :
    2 * forward (fun _ _ => n) x + x.length*n = x.length^2*n := by
  induction x with
  | nil => simp [forward]
  | cons a x ih =>
    rw [forward,total_const,List.length_cons]
    grind

end Ternary.FreesiaPairs
