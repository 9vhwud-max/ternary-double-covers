import Ternary.OwletShell

/-! An integral common denominator for fractional neighbourhood charges. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

noncomputable def flag (p : Prop) : Nat := if p then 1 else 0

noncomputable def size (A : Word Bool d → Prop) :=
  maskSum d (fun m => flag (A m))

noncomputable def deg (A : Word Bool d → Prop) (m : Word Bool d) :=
  sumI (fun i => flag (A (other m i)))

theorem flag_mono {a b : Prop} (p : a → b) : flag a ≤ flag b := by
  unfold flag
  by_cases h : a
  · rw [ite_eq_left h,ite_eq_left (p h)];exact Nat.le_refl _
  rw [ite_eq_right h];exact Nat.zero_le _

theorem small_flag (a : Prop) : flag a ≤ 1 := by
  unfold flag;split <;> omega

theorem deg_max (A : Word Bool d → Prop) (m : Word Bool d) : deg A m ≤ d := by
  have t := sumI_mono (fun i => small_flag (A (other m i)))
  rw [Lapwing.sumI_const,Nat.mul_one] at t
  exact t

theorem deg_hit {A : Word Bool d → Prop} (t : A (other m i)) : 0 < deg A m := by
  have a := sumI_ge (fun j => flag (A (other m j))) i
  rw [show flag (A (other m i)) = 1 from ite_eq_left t] at a
  exact a

theorem size_hit {A : Word Bool d → Prop} (t : A m) : 0 < size A := by
  have a := entry (fun m => flag (A m)) m
  rw [show flag (A m) = 1 from ite_eq_left t] at a
  exact a

theorem count_degree (A : Word Bool d → Prop) :
    maskSum d (deg A) = d * size A := by
  unfold deg size
  rw [across (fun m i => flag (A (other m i)))]
  simp only [mirror (fun m => flag (A m)),Lapwing.sumI_const]

def scale : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * scale n

def share : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, k => if k = n+1 then scale n else (n+1) * share n k

theorem scale_pos (n : Nat) : 0 < scale n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem share_eq {k : Nat} (h : 0 < k) (g : k ≤ d) :
    share d k * k = scale d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [share,scale]
    split
    · next e => rw [e,Nat.mul_comm]
    · rw [Nat.mul_assoc,ih (by omega)]

theorem share_rev {k t : Nat} (h : 0 < k) (e : k ≤ t) (g : t ≤ d) :
    share d t ≤ share d k := by
  apply Nat.le_of_mul_le_mul_right _ h
  refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
  rw [share_eq (by omega) g,share_eq h (by omega)];exact Nat.le_refl _

end Ternary.Owlet
