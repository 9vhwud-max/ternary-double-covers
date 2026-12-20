import Ternary.FlowGainTerminal

/-! Exact shortfall at exterior/interior intersections, after allowing
all actual marked occurrences to contribute their layer tariff. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

open SupportCode
variable {M : Fin d → Window d → Nat}

noncomputable def debit (L : List (Box d)) (A : Fin d → Prop)
    (M : Fin d → Window d → Nat) (x : Window d) :=
  income L A (Outer L A (occupied L)) (Keep L A (occupied L)) (Foot.degree M) x +
    plus L A (Foot.degree M) x + penalty L A (occupied L) w x

noncomputable def credit (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (M : Fin d → Window d → Nat) (x : Window d) :=
  total L (charge A x) + minus L A (Foot.degree M) x + 2 * (w (h A x) * pocket L A C r x)

noncomputable def scar (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (M : Fin d → Window d → Nat) (x : Window d) :=
  debit L A M x - credit L A C r M x

noncomputable def spare (L : List (Box d)) (A C : Fin d → Prop)
    (r : Fin d → Nat) (M : Fin d → Window d → Nat) (x : Window d) :=
  credit L A C r M x - debit L A M x

private theorem rebate {t : Window d → Nat} (m : Moment L A t) :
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

theorem joint (cov : Double L) (five : size A = 5) (n : Two L A C)
    (p : Pick L A M (occupied L)) (r : Fin d → Nat) :
    4381128 * 4^d + 1024 * census 1 1 (spare L A C r M) ≤
      4374528 * (2^d * L.length) + 1024 * census 1 1 (scar L A C r M) +
        2048 * pool A (toll L A C r) := by
  have e (x) : debit L A M x + spare L A C r M x = credit L A C r M x + scar L A C r M x := by
    unfold spare scar; omega
  have b := congrArg (census 1 1) (funext e)
  unfold credit debit at b
  simp only [census_add,census_mul] at b
  have t := charges cov n p r
  have m := rebate (t:=Foot.degree M) (second cov p five)
  have u := budget A five L
  have a := all_words A w
  rw [five] at a
  have v : 18 * (4^5 * census 1 1 (fun x => w (h A x))) = 4381128 * 4^d := by
    rw [a,Nat.mul_left_comm,value,Nat.mul_comm]
  rw [Nat.mul_right_comm (2^d) 4272 L.length] at u
  simp only [pool,subtotal] at t ⊢
  omega

theorem recovery (cov : Double L) (five : size A = 5) (n : Two L A C)
    (p : Pick L A M (occupied L)) (r : Fin d → Nat)
    (budget : 1024 * census 1 1 (scar L A C r M) + 2048 * pool A (toll L A C r) ≤
      1024 * census 1 1 (spare L A C r M) + 6600 * 4^d) :
    2^d ≤ L.length := by
  have h := joint cov five n p r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]; omega

theorem compensation (cov : Double L) (five : size A = 5) (n : Two L A C)
    (p : Pick L A M (occupied L)) (o : Ordered L A C r)
    (sub : census 1 1 (scar L A C r M) ≤ census 1 1 (spare L A C r M)) :
    182547 * 2^d ≤ 182272 * L.length ∧
    ∀ U, (∀ x, U x ≤ 1) → subtotal U (count L) ≤ subtotal U (fun _ => 1) →
      182272 * (subtotal U (fun _ => 1) - subtotal U (count L)) + 275 * 4^d ≤
        182272 * (subtotal (outside U) (count L) - subtotal (outside U) (fun _ => 1)) := by
  have t := joint cov five n p r
  have z : pool A (toll L A C r) = 0 := by simp [pool,subtotal,no_toll o,census_const]
  have h : 182547 * 4^d ≤ 182272 * (2^d * L.length) := by omega
  constructor
  · rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow],
        Nat.mul_left_comm 182547,Nat.mul_left_comm 182272] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)
  intro U binary loss
  have m := partition binary (count L)
  rw [census_count] at m
  have a := partition binary (fun _ => 1)
  rw [census_const,Nat.one_mul] at a
  change _ = 4^d at a
  omega

end Ternary.Active.Refine.Cascade.Flow
