import Ternary.LimeEnergySphere

/-! Exact integer estimates for the radius near one third of the dimension. -/
namespace Ternary.LimeEnergy
set_option maxHeartbeats 3500000
set_option maxRecDepth 2000

private theorem bottom (n : Nat) : choose n 0 = 1 := by
  induction n <;> simp_all [choose]

private theorem above (n k : Nat) (h : n<k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => rw [choose,ite_eq_right (by omega)]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih k (by omega),ih (k+1) (by omega)]

private theorem diag (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,above _ _ (by omega)]

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n*(n+1)

private theorem step (n : Nat) : fact (n+1) = fact n*(n+1) := rfl

private theorem pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => rw [fact];exact Nat.mul_pos ih (by omega)

theorem identity (k l : Nat) :
    fact (k+l) = choose (k+l) k * fact k * fact l := by
  induction k generalizing l with
  | zero => simp [bottom,fact]
  | succ k ih =>
    induction l with
    | zero => simp [diag,fact]
    | succ l il =>
      have a := ih (l+1)
      rw [show k+(l+1)=k+1+l by omega] at a
      rw [show k+1+(l+1)=k+1+l+1 by omega,fact,choose,step k,step l]
      rw [step l] at a
      rw [step k] at il
      grind

private theorem init (r : Nat) (h : r ≤ 40) :
    20^r*fact r*fact (2*r) ≤ 8*3^r*fact (3*r) := by
  have v : ∀ r : Fin 41, 20^r.val*fact r.val*fact (2*r.val) ≤
      8*3^r.val*fact (3*r.val) := by decide +kernel
  exact v ⟨r,by omega⟩

private theorem tail (r : Nat) (h : 40 ≤ r) :
    20*((r+1)*(2*r+1)*(2*r+2)) ≤ 3*((3*r+1)*(3*r+2)*(3*r+3)) := by
  have f : 20*((2*r+1)*(2*r+2)) ≤ 9*((3*r+1)*(3*r+2)) := by
    have := Nat.mul_le_mul_left r h
    grind
  have := Nat.mul_le_mul_left (r+1) f
  grind

private theorem raw (r : Nat) :
    20^r*fact r*fact (2*r) ≤ 8*3^r*fact (3*r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases e : r+1 ≤ 40
    · exact init _ e
    have t := Nat.mul_le_mul ih (tail r (by omega))
    rw [Nat.pow_succ,Nat.pow_succ 3,show 2*(r+1)=2*r+1+1 by omega,
        show 3*(r+1)=3*r+1+1+1 by omega,
        step r,step (2*r+1),step (2*r),
        step (3*r+1+1),step (3*r+1),step (3*r),show 2*r+1+1=2*r+2 by omega,
        show 3*r+1+1+1=3*r+3 by omega,show 3*r+1+1=3*r+2 by omega]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))

theorem binom (d r : Nat) (l : 3*r ≤ d) :
    20^r ≤ 8*3^r*choose d r := by
  have t := raw r
  have q := identity r (2*r)
  rw [show r+2*r=3*r by omega] at q
  rw [q,←Nat.mul_assoc _ _ (fact (2*r)),←Nat.mul_assoc _ _ (fact r)] at t
  have a := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right t (pos (2*r))) (pos r)
  have b : choose (3*r) r ≤ choose d r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      apply Nat.le_trans (ih (by omega))
      rw [←Nat.add_assoc]
      cases r with
      | zero => exact Nat.le_refl _
      | succ r => rw [choose];omega
  exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

end Ternary.LimeEnergy
