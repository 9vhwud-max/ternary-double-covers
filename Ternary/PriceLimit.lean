import Ternary.Beta
import Ternary.Transform

/-!
# A sharp asymptotic limit to the original layer-price method
The constructed profile is a rational test vector for the inequalities,
not a covering. Everything is scaled to natural numbers. It is tested
simultaneously against all nonnegative layer weights and multipliers.
-/
namespace Ternary.Chart.Relax
variable {d D : Nat} {h : Nat → Nat → Nat}

/-- A single price must allow the diagonal q=r at the two integers
bracketing 2k/3, with the appropriate multiplicities. -/
theorem floor_price (s : Majorant d) (k t : Nat) (hk : k ≤ d) (ht : t ≤ d) :
    90*s.F t + 20*k*s.F (t+1) ≤ 3*s.K k t := by
  let u := k/3
  have h0 := s.localCap t k (2*u) (2*u) ht hk (Nat.le_refl _) (by unfold u; omega)
  have alt : k=3*u ∨ k=3*u+1 ∨ k=3*u+2 := by unfold u; omega
  rcases alt with e | e | e
  · rw [e] at h0 ⊢; grind
  · have h1 := s.localCap t k (2*u+1) (2*u+1) ht hk (Nat.le_refl _) (by omega)
    rw [e] at h1 ⊢; grind
  · have h1 := s.localCap t k (2*u+1) (2*u+1) ht hk (Nat.le_refl _) (by omega)
    have h2 := s.localCap t k (2*u+2) (2*u+2) ht hk (Nat.le_refl _) (by omega)
    rw [e] at h1 h2 ⊢; grind

/-- Marking a pair side transports one price to the preceding layer. -/
theorem transport1 (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (F : Nat → Nat) :
    bin d (fun k r => k*(h k r * costWeight r (fun t => F (t+1)) 0)) =
      bin d (fun t r => t*(3^r*(h 1 (t-1)*F t))) := by
  cases d with
  | zero => simp [bin]
  | succ n =>
    rw [mark,mark]
    exact congrArg ((n+1)*·) (by
      simpa only [Nat.add_comm 1, Nat.add_sub_cancel] using
        transport0 adj (fun t => F (t+1)) n 1 (by omega))

theorem layer_credit (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (t : Nat) (ht : t ≤ d) :
    180*D ≤ 90*h 0 t + 20*t*h 1 (t-1) := by
  have he := base t ht
  cases t with
  | zero => simp; omega
  | succ t =>
    have hm : h 0 (t+1) ≤ h 0 t := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t+9 by omega)
      rw [base t (by omega), ← he]
      exact Nat.mul_le_mul_right _ (by omega)
    have ha := adj 0 t (by omega)
    change h 0 (t+1)+h 1 t = 3*h 0 t at ha
    have hz := Nat.mul_le_mul_left (20*(t+1))
      (show 2*h 0 (t+1) ≤ h 1 t by omega)
    rw [Nat.add_sub_cancel]
    grind

def value (h : Nat → Nat → Nat) (s : Majorant d) :=
  bin d (fun k r => h k r * costWeight r (s.K k) 0)

theorem test_floor (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (F : Nat → Nat) (K : Nat → Nat → Nat)
    (hf : ∀ k t, k ≤ d → t ≤ d → 90*F t + 20*k*F (t+1) ≤ 3*K k t) :
    D * allWeight d (fun t => 60*F t) 0 ≤ bin d (fun k r => h k r * costWeight r (K k) 0) := by
  have ha : bin d (fun k r => 90*(h k r*costWeight r F 0) +
      20*(k*(h k r*costWeight r (fun t => F (t+1)) 0))) ≤ 3*bin d (fun k r => h k r * costWeight r (K k) 0) := by
    rw [← scale]
    apply monotone
    intro k r e
    have hb : costWeight r (fun t => 90*F t+20*k*F (t+1)) 0 ≤
        costWeight r (fun t => 3*K k t) 0 := by
      apply cw_le; intro j _ hj
      exact hf k j (by omega) (by omega)
    rw [cw_plus, cw_scale, cw_scale, cw_scale] at hb
    have := Nat.mul_le_mul_left (h k r) hb
    grind
  rw [plus, scale, scale, transport1 adj F] at ha
  have e := transport0 adj F d 0 (by omega)
  simp only [Nat.zero_add] at e
  rw [e, ← scale, ← scale, ← plus] at ha
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  apply Nat.le_trans _ ha
  rw [weighted, ← scale, ← scale]
  apply monotone
  intro t r ht
  rw [Nat.zero_add]
  have := Nat.mul_le_mul_left (3^r*F t) (layer_credit base adj t (by omega))
  grind

theorem test_layers (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)
    (s : Majorant d) :
    D * allWeight d (fun t => 60*s.F t) 0 ≤ value h s :=
  test_floor base adj s.F s.K (floor_price s)

def mass (d : Nat) (h : Nat → Nat → Nat) := bin d (fun k r => h k r * 2^r)

theorem mass_le (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t) :
    (d+1)*mass d h ≤ 18*D*4^d := by
  have e := transport0 adj (fun _ => 1) d 0 (by omega)
  simp only [Nat.zero_add, constant_cw, Nat.mul_one] at e
  have hv : 4*bin (d+1) (fun t r => t*(3^r*h 0 (t-1))) ≤
      bin (d+1) (fun _ r => 3^r*(18*D)) := by
    rw [← scale]
    apply monotone
    intro t r ht
    cases t with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      rw [← base t (by omega), ← Nat.mul_assoc, Nat.mul_left_comm (4*(t+1))]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  rw [mark, ← weighted (d+1) (fun _ => 18*D) 0, constant_aw, Nat.pow_succ] at hv
  simp only [Nat.add_sub_cancel] at hv
  unfold mass
  rw [e]
  grind

/-- Both signs of the volume multiplier are allowed. The conclusion
is a limit on certificates, not an upper bound on the true minimum. -/
theorem ceiling {a b cap goal : Nat} (s : Majorant d)
    (bound : ∀ k, k ≤ d →
       2^k*(a+costWeight (d-k) (s.K k) 0) ≤ cap+b*2^k)
    (strict : (goal-1)*cap + b*(2*3^d) <
       a*(2*3^d) + allWeight d (fun t => 60*s.F t) 0) :
    (d+1)*(goal-1) < 18*2^d := by
  obtain ⟨D,h,hp,base,adj⟩ := beta_exists d
  have h0 : h 0 0 = 2*D := by have := base 0 (by omega); omega
  have vol : bin d h = 2*3^d*D := by
    have e := volume adj d 0 0 (by omega)
    simp only [Nat.zero_add,h0] at e
    rw [e]; ac_rfl
  have ht : bin d (fun k r => 2^d*a*h k r + 2^d*(h k r*costWeight r (s.K k) 0)) ≤
      bin d (fun k r => cap*(h k r*2^r) + 2^d*b*h k r) := by
    apply monotone
    intro k r e
    have hb := bound k (by omega)
    rw [show d-k=r by omega] at hb
    have hx := Nat.mul_le_mul_left (h k r*2^r) hb
    rw [show 2^d=2^k*2^r by rw [← Nat.pow_add, e]]
    grind
  rw [plus,scale,scale,plus,scale,scale,vol] at ht
  have hs := Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n := d)) hp)
  have hw := Nat.mul_le_mul_left (2^d) (test_layers base adj s)
  have hh : 2^d*D*((goal-1)*cap) < cap*mass d h := by
    unfold mass
    unfold value at hw
    grind
  have hi := Nat.mul_le_mul_left cap (mass_le base adj)
  rw [show 4^d=2^d*2^d by rw [← Nat.mul_pow]] at hi
  have := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh (Nat.succ_pos d)) (show
      (d+1)*(cap*mass d h) ≤ cap*(18*D*(2^d*2^d)) by rw [Nat.mul_left_comm]; exact hi)
  apply Nat.lt_of_mul_lt_mul_left (a := cap*D*2^d)
  grind

theorem certificate_ceiling {goal : Nat} (s : Certificate d goal) :
    (d+1)*(goal-1) < 18*2^d :=
  ceiling (a := s.a) (b := 0) (cap := s.cap) s.toMajorant
    (fun k hk => by simpa using s.boxCap k hk) (by simpa using s.strict)

end Ternary.Chart.Relax
