import Ternary.PriceLimit

/-! # Projective consistency of the rational profiles
For the same moment table, the mean of all slices of the profile in
dimension n+1 is exactly the n-dimensional profile. Values in dimension n
are expressed in units of 1/(2^n D), so the identity carries a factor two. -/
namespace Ternary.Chart.Relax

variable {n d D : Nat} {h : Nat → Nat → Nat}

def evalPrice (h : Nat → Nat → Nat) (n : Nat) (g : Nat → Nat) :=
  bin n fun k r => h k r * 2^r * g k

def up (n : Nat) (g : Nat → Nat) (k : Nat) :=
  (n+1-k)*g k + 2*k*g (k-1)

def layerPrice (s : Majorant n) (k : Nat) :=
  2^k*costWeight (n-k) (s.K k) 0

theorem const_eval (n c : Nat) :
    evalPrice h n (fun _ => c) = c*mass n h := by
  unfold evalPrice mass
  rw [← scale]
  exact agree (fun k r _ => Nat.mul_comm _ _)

theorem vol_eval (h0 : h 0 0 = 2*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t) (hn : n ≤ d) :
    evalPrice h n (fun k => 2^k) = 2^n*D*(2*3^n) := by
  have e := volume adj n 0 0 (by omega)
  simp only [Nat.zero_add,h0] at e
  have he : evalPrice h n (fun k => 2^k) = 2^n*bin n h := by
    rw [evalPrice, ← scale]
    apply agree
    intro k r hk
    rw [← hk, Nat.pow_add]
    ac_rfl
  rw [he,e]; ac_rfl

theorem eval_floor (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t) (hn : n ≤ d)
    (F : Nat → Nat) (K : Nat → Nat → Nat)
    (hf : ∀ k t, k ≤ n → t ≤ n → 90*F t + 20*k*F (t+1) ≤ 3*K k t) :
    2^n*D*allWeight n (fun t => 60*F t) 0 ≤ evalPrice h n
      (fun k => 2^k*costWeight (n-k) (K k) 0) := by
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (test_floor (fun t ht => base t (by omega))
    (fun k t ht => adj k t (by omega)) F K hf))
  unfold evalPrice
  rw [← scale]
  apply monotone
  intro k r e
  dsimp only
  rw [show n-k = r by omega, show 2^n = 2^k*2^r by rw [← Nat.pow_add,e]]
  exact Nat.le_of_eq (by ac_rfl)

theorem eval_layer (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t) (hn : n ≤ d)
    (s : Majorant n) : 2^n*D*allWeight n (fun t => 60*s.F t) 0 ≤ evalPrice h n (layerPrice s) :=
  eval_floor base adj hn s.F s.K (floor_price s)

private theorem other_mark (n : Nat) (f : Nat → Nat → Nat) :
    bin (n+1) (fun k r => r*f k r) = (n+1)*bin n (fun k r => f k (r+1)) := by
  have flip (m : Nat) (F : Nat → Nat → Nat) :
      bin m F = bin m (fun k r => F r k) := by
    induction m generalizing F with
    | zero => rfl
    | succ m ih =>
      rw [bin,bin, Nat.add_comm]
      congr 1 <;> exact ih _
  rw [flip,mark,flip n]

theorem projected (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (hn : n+1 ≤ d) (g : Nat → Nat) :
    evalPrice h (n+1) (up n g) = 2*(3*(n+1))*evalPrice h n g := by
  have e : evalPrice h (n+1) (up n g) =
      bin (n+1) (fun k r => r*(h k r*2^r*g k) + k*(2*h k r*2^r*g (k-1))) := by
    apply agree
    intro k r he
    unfold up
    rw [show n+1-k=r by omega]
    grind
  rw [e,plus,other_mark,mark,evalPrice,← scale,← scale,← plus,← scale]
  apply agree
  intro k r he
  rw [Nat.add_sub_cancel, Nat.pow_succ]
  have := congrArg (fun a => 2*(n+1)*a*2^r*g k) (adj k r (by omega))
  grind

theorem eval_combine {i j a : Nat} {f g : Nat → Nat} :
    evalPrice h n (fun k => i*f k+j*g k+a*2^k) =
      i*evalPrice h n f + j*evalPrice h n g + a*evalPrice h n (fun k => 2^k) := by
  unfold evalPrice
  rw [← scale,← scale,← scale,← plus,← plus]
  apply agree
  intro k r _
  grind

end Ternary.Chart.Relax
