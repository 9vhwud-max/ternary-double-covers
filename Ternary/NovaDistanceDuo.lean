import Ternary.BeaconCross

namespace Ternary.NovaDistance
open Lower Chart Beacon
set_option maxHeartbeats 1300000
variable {α : Type}

theorem duos_add (A : List α) (f g : α → α → Nat) :
    duos A (fun a b => f a b+g a b) = duos A f + duos A g := by
  induction A with
  | nil => rfl
  | cons a L ih => rw [duos,duos,duos,ih,total_plus];omega

theorem duos_scale (A : List α) (k : Nat) (f : α → α → Nat) :
    duos A (fun a b => k*f a b) = k*duos A f := by
  induction A with
  | nil => simp [duos]
  | cons a L ih => rw [duos,duos,ih,total_scale,Nat.mul_add]

theorem duos_const (A : List α) (k : Nat) :
    2*duos A (fun _ _ => k) + k*A.length = k*(A.length*A.length) := by
  induction A with
  | nil => simp [duos]
  | cons a L ih => rw [duos,total_const,List.length_cons];grind

theorem duos_le (A : List α) (f g : α → α → Nat) (p : ∀ a ∈ A, ∀ b ∈ A, f a b ≤ g a b) :
    duos A f ≤ duos A g := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    rw [duos,duos]
    exact Nat.add_le_add
      (total_le L _ _ (fun b m => p a List.mem_cons_self b (List.mem_cons_of_mem _ m)))
      (ih fun b m c n => p b (List.mem_cons_of_mem _ m) c (List.mem_cons_of_mem _ n))

end Ternary.NovaDistance
