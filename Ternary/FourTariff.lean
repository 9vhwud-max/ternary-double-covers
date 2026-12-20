import Ternary.BasinPool
import Ternary.CascadeSelect

/-! Small integer certificate. Price a box on its entire hit set, not
separately on the parts of that set lying in different islands. -/
namespace Ternary.Active.Refine.Cascade.Four
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {t : Window d → Nat}

def w : Nat → Nat
  | 0 => 136 | 1 => 120 | 2 => 150 | 3 => 174 | 4 => 28 | 5 => 84 | _ => 0

def g : Nat → Nat
  | 0 => 36 | 1 => 30 | 2 => 153 | _ => 0

def Q : Nat → Nat → Nat
  | 0, 0 | 1, 0 | 2, 0 | 1, 1 => 2520
  | _, 0 => 2448
  | 2, 1 => 2430
  | _, 1 => 2160
  | _, 2 => 2700
  | _, 3 => 3132
  | _, 4 => 504
  | _, 5 => 1512
  | _, _ => 0

set_option maxHeartbeats 2000000 in
theorem tariff : ∀ i j t : Fin 6, j.val ≤ i.val → t.val + i.val ≤ 5 →
    18*w j.val ≤ Q i.val j.val ∧
    9*w j.val + 3*w (j.val+1)*t.val + g j.val*(11-2*j.val)*t.val ≤
      Q i.val j.val + 3*g j.val*(t.val*t.val) := by decide +kernel

theorem ceiling : ∀ i : Fin 6, expand 1 i.val (Q i.val) ≤ 2^i.val * 2520 := by decide +kernel

theorem value : 18 * expand 3 5 w = 2489616 := by decide

noncomputable def charge (A : Fin d → Prop) (x : Window d) (b : Box d) :=
  oddHit x b * Q (k A b) (h A x)

theorem box_cap (A : Fin d → Prop) (five : size A = 5) (b : Box d) :
    census 1 1 (fun x => charge A x b) ≤ 2^d * 2520 := by
  have low : k A b ≤ size A := by
    apply Chart.sumI_mono
    intro i; split <;> omega
  have c : expand 1 (k A b) (Q (k A b)) ≤ 2^(k A b) * 2520 :=
    ceiling ⟨k A b,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k A b))
  unfold charge
  rw [on_box,Nat.mul_left_comm _ (2^d)]
  exact Nat.mul_le_mul_left _ c

theorem budget (A : Fin d → Prop) (five : size A = 5) (L : List (Box d)) :
    census 1 1 (fun x => total L (charge A x)) ≤ 2^d * 2520 * L.length := by
  rw [census_total]
  exact Nat.le_trans (total_le L _ (fun _ => 2^d * 2520) (fun b _ => box_cap A five b))
    (Nat.le_of_eq (total_const _ _))

noncomputable section

def expense (L : List (Box d)) (A : Fin d → Prop) (t : Window d → Nat) (x : Window d) :=
  18 * ((w (h A x) * active L A x) * count L x) +
  18 * (w (h A x) * Y L A x * occupied L x) + 6*(occupied L x * (w (h A x+1)*t x))

def plus (L : List (Box d)) (A : Fin d → Prop) (t : Window d → Nat) (x : Window d) :=
  occupied L x * (2*g (h A x)*(11-2*h A x)*t x)

def minus (L : List (Box d)) (A : Fin d → Prop) (t : Window d → Nat) (x : Window d) :=
  occupied L x * (6*g (h A x)*(t x*t x))

private theorem rebate (m : Moment L A t) :
    census 1 1 (minus L A t) ≤ census 1 1 (plus L A t) := by
  let P (n : Nat) (x : Window d) := (2*g n*(11-2*n)) *
    (if h A x = n then occupied L x * t x else 0)
  let R (n : Nat) (x : Window d) := (6*g n) *
    (if h A x = n then occupied L x * (t x * t x) else 0)
  have b (n) (lo : n ≤ 2) : census 1 1 (R n) ≤ census 1 1 (P n) := by
    unfold R P
    rw [census_mul,census_mul]
    have a := Nat.mul_le_mul_left (2*g n) (m n lo)
    rw [←Nat.mul_assoc,←Nat.mul_assoc, Nat.mul_right_comm 2 _ 3] at a
    exact a
  have eq (x) : minus L A t x = R 0 x + R 1 x + R 2 x ∧
      plus L A t x = P 0 x + P 1 x + P 2 x := by
    unfold minus plus P R
    have : ∀ n, 3 ≤ n → g n = 0 := by
      intro n l; obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_comm]; rfl
    rcases (show h A x = 0 ∨ h A x = 1 ∨ h A x = 2 ∨ 3 ≤ h A x by omega) with e|e|e|e
    · simp [e,Nat.mul_left_comm]
    · simp [e,Nat.mul_left_comm]
    · simp [e,Nat.mul_left_comm]
    · simp [this _ e,show h A x ≠ 0 by omega,show h A x ≠ 1 by omega,show h A x ≠ 2 by omega]
  rw [funext (fun x => (eq x).1),funext (fun x => (eq x).2)]
  simp only [census_add]
  exact Nat.add_le_add (Nat.add_le_add (b 0 (by decide)) (b 1 (by decide))) (b 2 (by decide))

private theorem point (cov : Double L)
    (off : ∀ x, Y L A x = 0 → t x = 0)
    (support : ∀ {x b}, b ∈ L → oddHit x b = 1 → t x + k A b ≤ 5)
    (x : Window d) :
    expense L A t x + plus L A t x ≤ total L (charge A x) + minus L A t x := by
  by_cases e : count L x = 0
  · simp [expense,plus,occupied,e]
  have o : occupied L x = 1 := by simp [occupied,e]
  have n : 2 ≤ count L x := by
    have a := carry_formula cov x
    unfold count at *; omega
  have v := outside_odd (L:=L) (A:=A) x
  by_cases y : Y L A x = 0
  · simp only [expense,plus,minus,y,show active L A x = 1 by omega,off x y,
      Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_one,←Nat.mul_assoc]
    change 18 * w (h A x) * total L (oddHit x) ≤ total L (charge A x)
    rw [←total_scale]
    apply total_le; intro b a
    rcases (show oddHit x b = 0 ∨ oddHit x b = 1 by unfold oddHit; omega) with z|z
    · simp [z,charge]
    have l := layers (A:=A) a z
    have r := support a z
    rw [charge,z,Nat.mul_one,Nat.one_mul]
    exact (tariff ⟨k A b,by omega⟩ ⟨h A x,by omega⟩ ⟨t x,by omega⟩ l r).1
  let F := expense L A t x + plus L A t x - minus L A t x
  have cb (b : Box d) (a : b ∈ L) : F * oddHit x b ≤ 2 * charge A x b := by
    rcases (show oddHit x b = 0 ∨ oddHit x b = 1 by unfold oddHit; omega) with z|z
    · simp [z,charge]
    have l := layers (A:=A) a z
    have r := support a z
    have q := (tariff ⟨k A b,by omega⟩ ⟨h A x,by omega⟩ ⟨t x,by omega⟩ l r).2
    simp only [F,expense,plus,minus,charge,z,o,show Y L A x = 1 by omega,
      show active L A x = 0 by omega,Nat.mul_one,Nat.one_mul,Nat.mul_zero,
      Nat.zero_mul,Nat.zero_add,Nat.mul_assoc] at q ⊢
    omega
  have l := total_le L _ _ cb
  rw [total_scale,total_scale] at l
  have ll : 2 * F ≤ 2 * total L (charge A x) :=
    Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ n) l
  unfold F at ll
  omega

theorem pooled (cov : Double L) (five : size A = 5)
    (off : ∀ x, Y L A x = 0 → t x = 0)
    (support : ∀ {x b}, b ∈ L → oddHit x b = 1 → t x + k A b ≤ 5)
    (m : Moment L A t) :
    census 1 1 (expense L A t) ≤ 2^d * 2520 * L.length := by
  have q := census_mono 1 1 (point cov off support)
  rw [census_add,census_add] at q
  have := rebate m
  have := budget A five L
  omega

end
end Ternary.Active.Refine.Cascade.Four
