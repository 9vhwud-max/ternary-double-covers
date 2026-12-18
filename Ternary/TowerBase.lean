import Ternary.PriceLimit

/-!
# Small-dimensional tests on a consistent family of profiles

The same moments realize all sections at once. The two extra prices
need only ranks four and six. For the gap above dimension ten we check
rank eleven and use monotonicity of the normalized mass from there on.
-/
namespace Ternary.Chart.Relax

def floorSize (n : Nat) : Nat :=
  [2,3,6,11,21,41,76,141,262,489,916,1724,3261,6185][n]?.getD 0

-- A common denominator for t = 0,...,13.
private def W := 217283974140808575

private def table : Nat → Nat → Nat
  | 0, t => 18*W/(4*t+9)
  | k+1, t => 3*table k t - table k (t+1)

private theorem initial : ∀ t : Fin 14, (4*t.val+9)*table 0 t.val = 18*W := by
  decide +kernel

variable {d D : Nat} {h : Nat → Nat → Nat}
    (base : ∀ t, t ≤ d → (4*t+9)*h 0 t = 18*D)
    (adj : ∀ k t, k+t < d → h k (t+1) + h (k+1) t = 3*h k t)

include base adj in
private theorem scaled (k t : Nat) (hd : k+t ≤ d) (hu : k+t ≤ 13) :
    W*h k t = D*table k t := by
  induction k generalizing t with
  | zero =>
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*t+9 by omega)
    rw [Nat.mul_left_comm _ W, base t (by omega), Nat.mul_left_comm _ D,
        show (4*t+9)*table 0 t = 18*W from initial ⟨t,by omega⟩]
    ac_rfl
  | succ k ih =>
    rw [table, Nat.mul_sub, Nat.mul_left_comm D 3, ← ih t (by omega) (by omega),
        ← ih (t+1) (by omega) (by omega), Nat.mul_left_comm 3 W,
        ← adj k t (by omega), Nat.mul_add, Nat.add_sub_cancel_left]

include adj in
private theorem mass_aw {n : Nat} (hn : n ≤ d) :
    mass n h = allWeight n (h 0) 0 := by
  have e := transport0 adj (fun _ => 1) n 0 (by omega)
  simp only [Nat.zero_add, constant_cw, Nat.mul_one] at e
  simpa only [mass, weighted, Nat.zero_add] using e

include base adj in
private theorem mass_eq {n : Nat} (hn : n ≤ d) (hu : n ≤ 13) :
    W*mass n h = D*allWeight n (table 0) 0 := by
  rw [mass_aw adj hn, weighted, weighted, ← scale, ← scale]
  apply agree
  intro t r he
  rw [Nat.zero_add, Nat.mul_left_comm W, scaled base adj 0 t (by omega) (by omega)]
  ac_rfl

set_option maxHeartbeats 1200000 in
private theorem small : ∀ n : Fin 14,
    2^n.val*W*floorSize n.val ≤ allWeight n.val (table 0) 0 := by
  decide +kernel

include base adj in
theorem low_mass {n : Nat} (hn : n ≤ d) (hu : n ≤ 13) :
    2^n*D*floorSize n ≤ mass n h := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < W)
  rw [mass_eq base adj hn (by omega)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_left D (small ⟨n, by omega⟩))

include base adj in
private theorem price {n b : Nat} (hn : n ≤ d) (hu : n ≤ 13) (g : Nat → Nat)
    (hg : 2^n*W*b ≤ bin n (fun k r => table k r*2^r*g k)) :
    2^n*D*b ≤ bin n (fun k r => h k r*2^r*g k) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < W)
  apply Nat.le_trans (Nat.le_of_eq (show W*(2^n*D*b) = D*(2^n*W*b) by ac_rfl))
  apply Nat.le_trans (Nat.mul_le_mul_left D hg)
  rw [← scale, ← scale]
  apply monotone
  intro k r he
  rw [← Nat.mul_assoc D, ← Nat.mul_assoc D, ← scaled base adj k r (by omega) (by omega)]
  exact Nat.le_of_eq (by ac_rfl)

include base adj in
theorem four_price (hd : 4 ≤ d) :
    2^4*D*606 ≤ bin 4 (fun k r => h k r*2^r*([59,52,38,23,0][k]?.getD 0)) :=
  price base adj hd (by decide) (fun k => [59,52,38,23,0][k]?.getD 0) (by decide +kernel)

include base adj in
theorem six_price (hd : 6 ≤ d) :
    2^6*D*167 ≤ bin 6 (fun k r => h k r*2^r*([5,5,4,3,2,1,0][k]?.getD 0)) :=
  price base adj hd (by decide) (fun k => [5,5,4,3,2,1,0][k]?.getD 0) (by decide +kernel)

include base in
private theorem decrease {n : Nat} (hn : n < d) :
    allWeight n (h 0) 1 ≤ allWeight n (h 0) 0 := by
  rw [weighted, weighted]
  apply monotone
  intro k r he
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k+9 by omega)
  rw [Nat.zero_add, base k (by omega), ← base (1+k) (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem eleven :
    allWeight 11 (table 0) 0 < 2^11*W*(2^11-1) := by decide +kernel

include base adj in
theorem gap (hp : 0 < D) (hd : 11 ≤ d) :
    mass d h ≤ 2^d*D*(2^d-1) := by
  suffices aux : ∀ n, 11 ≤ n → n ≤ d → mass n h ≤ 2^n*D*(2^n-1) from
    aux d hd (Nat.le_refl _)
  intro n hl
  induction hl with
  | refl =>
    intro hn
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < W)
    rw [mass_eq base adj hn (by decide)]
    apply Nat.le_trans (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left eleven hp))
    exact Nat.le_of_eq (by ac_rfl)
  | @step n hn ih =>
    intro hnd
    have hm := ih (by omega)
    rw [mass_aw adj (by omega : n ≤ d)] at hm
    rw [mass_aw adj hnd, allWeight, Nat.pow_succ]
    have ht := decrease base (by omega : n < d)
    have he := Nat.mul_le_mul_left (2^n*2*D)
      (show 2*(2^n-1) ≤ 2^n*2-1 by omega)
    grind

end Ternary.Chart.Relax
