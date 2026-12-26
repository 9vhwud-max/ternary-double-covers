import Ternary.OwletShare

/-! A dimension-free matching inequality by squaring a pair of active neighbours. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- A square neighbourhood lemma. Every active vertex has a
charged neighbour. Two active vertices with a common charged
neighbour force the other common neighbour to be charged too. -/
structure Collar (A C : Word Bool d → Prop) : Prop where
  paid : ∀ u, A u → 0 < deg C u
  square : ∀ v i j, C v → A (other v i) → A (other v j) → C (other (other v i) j)

variable {A C : Word Bool d → Prop}

theorem reverse_degree (s : Collar A C) (c : C m) (a : A (other m i)) :
    deg A m ≤ deg C (other m i) := by
  apply sumI_mono
  exact fun j => flag_mono (s.square m i j c a)

noncomputable def send (A C : Word Bool d → Prop) (m : Word Bool d) (i : Fin d) :=
  if A m then share d (deg C m) * flag (C (other m i)) else 0

theorem sends (s : Collar A C) (m : Word Bool d) :
    sumI (send A C m) = scale d * flag (A m) := by
  by_cases a : A m
  · change sumI (fun i => send A C m i) = _
    simp only [send,flag,ite_eq_left a,Nat.mul_one,sumI_mul]
    exact share_eq (s.paid m a) (deg_max _ _)
  change sumI (fun i => send A C m i) = _
  simp only [send,flag,ite_eq_right a,Nat.mul_zero,sumI_zero]

theorem receives (s : Collar A C) (m : Word Bool d) :
    sumI (fun i => send A C (other m i) i) ≤ scale d * flag (C m) := by
  have y (i : Fin d) :
      send A C (other m i) i ≤
        (flag (C m) * share d (deg A m)) * flag (A (other m i)) := by
    rw [send,(toggle m i).2.1]
    by_cases a : A (other m i)
    · simp only [ite_eq_left a,show flag (A (other m i)) = 1 from ite_eq_left a,Nat.mul_one]
      by_cases c : C m
      · rw [show flag (C m) = 1 from ite_eq_left c,Nat.mul_one,Nat.one_mul]
        exact share_rev (deg_hit a) (reverse_degree s c a) (deg_max C _)
      rw [show flag (C m) = 0 from ite_eq_right c,Nat.mul_zero];exact Nat.zero_le _
    rw [ite_eq_right a];exact Nat.zero_le _
  refine Nat.le_trans (sumI_mono y) ?_
  rw [sumI_mul,Nat.mul_assoc]
  change flag (C m) * (share d (deg A m) * deg A m) ≤ _
  by_cases a : 0 < deg A m
  · rw [share_eq a (deg_max _ _),Nat.mul_comm];exact Nat.le_refl _
  rw [show deg A m = 0 by omega,Nat.mul_zero,Nat.mul_zero];exact Nat.zero_le _

theorem mass_change (f : Word Bool d → Fin d → Nat) :
    maskSum d (fun m => sumI (f m)) =
    maskSum d (fun m => sumI (fun i => f (other m i) i)) := by
  rw [across,across (fun m i => f (other m i) i)]
  apply congrArg sumI
  funext i
  exact (mirror (fun m => f m i) i).symm

theorem collar_size (s : Collar A C) : size A ≤ size C := by
  have t := mask_mono (receives s)
  rw [← mass_change (send A C)] at t
  simp only [sends s,grow] at t
  exact Nat.le_of_mul_le_mul_left t (scale_pos _)

end Ternary.Owlet
