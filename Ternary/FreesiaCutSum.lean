import Ternary.FreesiaCutEdges

/-! Exchange a positional pair sum and a finite sum. -/
namespace Ternary.FreesiaCut
open Cycle Lift
set_option maxHeartbeats 17400000
set_option maxRecDepth 17406

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
theorem swap_pairs (x : List α) (Y : List β) (g : α → α → β → Nat) :
    forward (fun a b => total Y (g a b)) x =
      total Y (fun i => forward (fun a b => g a b i) x) := by
  induction x with
  | nil => simp [forward,total_const]
  | cons a x ih =>
    simp only [forward,total_plus,ih]
    rw [transpose x]

theorem cap_pairs (x : List α) (g : α → α → Nat) (p : ∀ a ∈ x, ∀ b ∈ x, g a b≤n) :
    forward g x ≤ FreesiaScale.cost x.length*n := by
  induction x with
  | nil => simp [forward,FreesiaScale.cost]
  | cons a x ih =>
    have t := total_le x (g a) (fun _ => n)
      (fun b hb => p a (by simp) b (List.mem_cons_of_mem a hb))
    rw [total_const,Nat.mul_comm] at t
    rw [forward,List.length_cons,FreesiaScale.cost,Nat.add_mul]
    exact Nat.add_le_add t (ih (fun i hi j hj => p i (List.mem_cons_of_mem _ hi)
      j (List.mem_cons_of_mem _ hj)))

end Ternary.FreesiaCut
