import Ternary.Certificate

/-! The Pascal transform for the unrestricted layer-price relaxation.
`bin n f` is the sum over subsets of n positions, f depending on the
size of the subset and that of its complement. -/
namespace Ternary.Chart.Relax

def bin : Nat → (Nat → Nat → Nat) → Nat
  | 0, f => f 0 0
  | n+1, f => bin n (fun k r => f (k+1) r) + bin n (fun k r => f k (r+1))

variable {n : Nat} {f g : Nat → Nat → Nat}

theorem monotone (h : ∀ k r, k+r = n → f k r ≤ g k r) : bin n f ≤ bin n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [bin,bin]; exact Nat.add_le_add (ih fun k r e => h _ _ (by omega))
      (ih fun k r e => h _ _ (by omega))

theorem agree (h : ∀ k r, k+r = n → f k r = g k r) : bin n f = bin n g :=
  Nat.le_antisymm (monotone fun k r e => Nat.le_of_eq (h k r e))
    (monotone fun k r e => Nat.le_of_eq (h k r e).symm)

theorem plus (n : Nat) (f g : Nat → Nat → Nat) :
    bin n (fun k r => f k r + g k r) = bin n f + bin n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [bin,ih]; exact Nat.add_add_add_comm _ _ _ _

theorem scale (n a : Nat) (f : Nat → Nat → Nat) :
    bin n (fun k r => a*f k r) = a*bin n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [bin,ih,Nat.mul_add]

theorem mark (n : Nat) (f : Nat → Nat → Nat) :
    bin (n+1) (fun k r => k*f k r) = (n+1)*bin n (fun k r => f (k+1) r) := by
  induction n generalizing f with
  | zero => simp [bin]
  | succ n ih =>
    conv => lhs; rw [bin]
    have e (k r : Nat) : (k+1)*f (k+1) r = k*f (k+1) r + f (k+1) r := Nat.succ_mul _ _
    simp only [e, plus, ih]
    conv => rhs; rw [bin]
    rw [bin]
    grind

theorem weighted (n : Nat) (F : Nat → Nat) (t : Nat) :
    allWeight n F t = bin n (fun k r => 3^r*F (t+k)) := by
  induction n generalizing t with
  | zero => simp [allWeight,bin]
  | succ n ih =>
    rw [allWeight, bin, ih, ih, ← scale]
    simp only [Nat.pow_succ, Nat.add_assoc, Nat.add_comm 1, Nat.mul_comm _ 3,
      Nat.mul_assoc]

theorem constant_aw (n x t : Nat) : allWeight n (fun _ => x) t = 4^n*x := by
  induction n generalizing t with
  | zero => simp [allWeight]
  | succ n ih => rw [allWeight,ih,ih,Nat.pow_succ]; grind

theorem constant_cw (n x t : Nat) : costWeight n (fun _ => x) t = 2^n*x := by
  induction n generalizing t with
  | zero => simp [costWeight]
  | succ n ih => rw [costWeight,ih,ih,Nat.pow_succ]; grind

theorem cw_le {n : Nat} {F G : Nat → Nat} {t : Nat}
    (h : ∀ j, t ≤ j → j ≤ t+n → F j ≤ G j) : costWeight n F t ≤ costWeight n G t := by
  induction n generalizing t with
  | zero => exact h t (Nat.le_refl _) (Nat.le_refl _)
  | succ n ih =>
    rw [costWeight,costWeight]
    exact Nat.add_le_add (ih fun j hj he => h j (by omega) (by omega))
      (ih fun j hj he => h j hj (by omega))

theorem cw_plus (n : Nat) (F G : Nat → Nat) (t : Nat) :
    costWeight n (fun j => F j + G j) t = costWeight n F t + costWeight n G t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [costWeight, ih]; omega

theorem cw_scale (n a : Nat) (F : Nat → Nat) (t : Nat) :
    costWeight n (fun j => a * F j) t = a*costWeight n F t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [costWeight, ih, Nat.mul_add]

variable {d D : Nat} {h : Nat → Nat → Nat}

/-- The adjacent-rank identity gives a simultaneous change of basis for
every price vector. No divisibility hypothesis on the prices is needed. -/
theorem transfer (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (F : Nat → Nat) (n u t : Nat) (hn : u+t+n ≤ d) :
    bin n (fun k r => h (u+k) (t+r)*costWeight r F t) =
      allWeight n (fun j => h u j*F j) t := by
  induction n generalizing u t with
  | zero => rfl
  | succ n ih =>
    rw [allWeight, ← ih u (t+1) (by omega), ← ih u t (by omega), bin]
    rw [← scale, ← plus, ← plus]
    apply agree
    intro k r e
    rw [costWeight, show u+(k+1)=u+k+1 by omega,
      show t+(r+1)=t+r+1 by omega, show t+1+r=t+r+1 by omega]
    have hh := congrArg (· * costWeight r F t) (adj (u+k) (t+r) (by omega))
    grind

theorem transport0 (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (F : Nat → Nat) (n u : Nat) (hn : u+n ≤ d) :
    bin n (fun k r => h (u+k) r*costWeight r F 0) =
      bin n (fun t r => 3^r*(h u t*F t)) := by
  simpa only [weighted,Nat.zero_add] using transfer adj F n u 0 hn

theorem volume (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (n u t : Nat) (hn : u+t+n ≤ d) :
    bin n (fun k r => h (u+k) (t+r)) = 3^n*h u t := by
  induction n generalizing u t with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin]
    conv => lhs; lhs; arg 2; ext k r; rw [show u+(k+1)=u+1+k by omega]
    conv => lhs; rhs; arg 2; ext k r; rw [show t+(r+1)=t+1+r by omega]
    rw [ih (u+1) t (by omega), ih u (t+1) (by omega), ← Nat.mul_add, Nat.add_comm,
      adj u t (by omega), Nat.pow_succ, Nat.mul_assoc]

end Ternary.Chart.Relax
