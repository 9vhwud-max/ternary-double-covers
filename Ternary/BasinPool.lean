import Ternary.BasinPrice

namespace Ternary.Active.Refine.Cascade
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}
  {U V t : Window d → Nat}

noncomputable section

def income (L : List (Box d)) (A : Fin d → Prop) (U V t : Window d → Nat) (x : Window d) :=
  occupied L x * (32*w (h A x) * U x + 18*w (h A x)*V x + 6*w (h A x+1)*t x)

def plus (L : List (Box d)) (A : Fin d → Prop) (t : Window d → Nat) (x : Window d) :=
  occupied L x * (2*g (h A x)*(11-2*h A x)*t x)

def minus (L : List (Box d)) (A : Fin d → Prop) (t : Window d → Nat) (x : Window d) :=
  occupied L x * (6*g (h A x)*(t x*t x))

def Moment (L : List (Box d)) (A : Fin d → Prop) (t : Window d → Nat) :=
  ∀ n, n ≤ 2 →
    3*census 1 1 (fun x => if h A x = n then occupied L x * (t x * t x) else 0) ≤
      (11-2*n)*census 1 1 (fun x => if h A x = n then occupied L x * t x else 0)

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

private theorem local_charge (cov : Double L)
    (parts : ∀ x, U x + V x = 1) (off : ∀ x, V x = 0 → t x = 0)
    (support : ∀ {x b}, b ∈ L → oddHit x b = 1 → t x + k A b ≤ 5)
    (x : Window d) :
    income L A U V t x + plus L A t x ≤ total L (charge A x) + minus L A t x := by
  by_cases e : count L x = 0
  · simp [income,plus,occupied,e]
  have o : occupied L x = 1 := by simp [occupied,e]
  have n : 2 ≤ count L x := by
    have a := carry_formula cov x
    unfold count at *; omega
  let F := income L A U V t x + plus L A t x - minus L A t x
  have cb (b : Box d) (a : b ∈ L) : F * oddHit x b ≤ 2 * charge A x b := by
    have hh : oddHit x b = 0 ∨ oddHit x b = 1 := by unfold oddHit; omega
    rcases hh with z|z
    · simp [charge,z]
    have l := layers (A:=A) a z
    have r := support a z
    have q := tariff ⟨k A b,by omega⟩ ⟨h A x,by omega⟩ ⟨t x,by omega⟩ l r
    dsimp only at q
    have v := parts x
    rcases (show V x = 0 ∨ V x = 1 by omega) with y|y
    · simp only [F,income,plus,minus,charge,z,o,y,show U x = 1 by omega,off x y,
        Nat.mul_one,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
      omega
    · simp only [F,income,plus,minus,charge,z,o,y,show U x = 0 by omega,Nat.mul_one,
        Nat.one_mul,Nat.mul_zero,Nat.zero_add,Nat.mul_assoc] at *
      omega
  have l := total_le L _ _ cb
  rw [total_scale,total_scale] at l
  have ll : 2 * F ≤ 2 * total L (charge A x) :=
    Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ n) l
  unfold F at ll
  omega

theorem pooled (cov : Double L) (five : size A = 5)
    (parts : ∀ x, U x + V x = 1) (off : ∀ x, V x = 0 → t x = 0)
    (support : ∀ {x b}, b ∈ L → oddHit x b = 1 → t x + k A b ≤ 5)
    (m : Moment L A t) :
    census 1 1 (income L A U V t) ≤ 2^d * 4272 * L.length := by
  have q := census_mono 1 1 (local_charge cov parts off support)
  rw [census_add,census_add] at q
  have := rebate m
  have := budget A five L
  omega

end
end Ternary.Active.Refine.Cascade
