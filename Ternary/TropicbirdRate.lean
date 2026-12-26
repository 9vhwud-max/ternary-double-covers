import Ternary.TropicbirdShare

/-! Local ceilings and the shared global charge. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- A comparison that can ignore a donor with a large footprint if it does not meet
this row, or use the full adjustable quadratic estimate. -/
def Accepts (k p n : Nat) :=
  ∀ g, Account k p g → n * (p*2^k + saving k p) ≤ 2*n + p*g

def Compatible (L : List (Item d)) (r : Point d) :=
  ∀ a ∈ L, matchesAt r a.1 = 0 →
    ∃ n, 1 ≤ n ∧ Ceiling L r a.1 n ∧ Accepts (bridges r a.1) (units a) n

theorem scaled_bill (q : Twice L) (co : Compatible L r) (ha : a ∈ L) :
    2^d * (units a * volume r a.1 + extra r a) ≤
      2^d * (2 * base r a) + funded L r a := by
  by_cases h : matchesAt r a.1 = 0
  · obtain ⟨n,nz,v,z⟩ := co a ha h
    have y := z _ (account q ha h)
    have t := Nat.mul_le_mul_left (2^d) y
    rw [Nat.mul_add (2^d) (2*n)] at t
    have p := dominant v
    have res := Nat.le_trans t (Nat.add_le_add_left p _)
    simp only [volume,extra,base,ite_eq_left h,Nat.mul_one]
    apply Nat.le_of_mul_le_mul_left _ nz
    rw [Nat.mul_add n,Nat.mul_left_comm n (2^d),Nat.mul_left_comm n (2^d),Nat.mul_comm n 2]
    exact res
  · simp [volume,extra,h]

theorem joint_budget (q : Twice L) (co : Compatible L r) :
    2*2^d + total L (extra r) ≤ 2*total L (base r) + 2*total L (active r) := by
  have m := total_le L _ _ (fun a ha => scaled_bill q co ha)
  rw [total_scale,total_plus,total_plus,total_scale,total_scale] at m
  have v := binary_total q r
  unfold weighted at v
  rw [v] at m
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d from Nat.pow_pos (by decide))
  rw [Nat.mul_add (2^d) (2 * total L (base r))]
  exact Nat.le_trans m (Nat.add_le_add_left (funding q r) _)

/-- A numerical specialization of the local rate test. -/
def Gentle (L : List (Item d)) (r : Point d) :=
  ∀ a ∈ L, matchesAt r a.1 = 0 → 2 < units a * 2^(bridges r a.1) → ∀ e ∈ L, edge r a.1 e.1 ≠ 0 →
    firstFee r e ≤ 1 ∨ 4*firstFee r e ≤ bridges r a.1

theorem Gentle.compatible (v : Gentle L r) : Compatible L r := by
  intro a ha h
  let k := bridges r a.1
  by_cases small : units a * 2^k ≤ 2
  · refine ⟨2*2^d,by have y : 0 < 2^d := Nat.pow_pos (by decide); omega,?_,?_⟩
    · intro e _ _
      have z := units_range e
      unfold firstFee
      split
      · apply Nat.mul_le_mul (by omega)
        exact Nat.pow_le_pow_right (by decide) (bridges_le _ _)
      · omega
    · intro g u
      have y : k < 2 := by
        by_cases z : 2 ≤ k
        · have t : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) z
          have w := units_range a
          rcases w with e|e <;> rw [e] at small <;> omega
        · omega
      change (2*2^d)*(units a*2^k + saving k (units a)) ≤ _
      rcases (show k=0 ∨ k=1 by omega) with e|e <;> rcases units_range a with p|p <;>
        simp [p,e,saving] at small ⊢ <;> omega
  refine ⟨max 1 (k/4),by omega,?_,?_⟩
  · intro e he p
    have := v a ha h (by exact Nat.lt_of_not_ge small) e he p
    change firstFee r e ≤ 1 ∨ 4*firstFee r e ≤ k at this
    omega
  · intro g q
    apply q.scaled (units_range a) _ (by omega)
    change max 1 (k/4) = 1 ∨ 4 * max 1 (k/4) ≤ k
    omega

theorem affordable (h : ∀ e ∈ L, matchesAt r e.1 = 1 →
    units e = 1 ∧ bridges r e.1 = 0) : Gentle L r := by
  intro a _ _ _ e he _
  left
  unfold firstFee
  split
  · rename_i p; simp [(h _ he p).1,(h _ he p).2]
  · decide

end Ternary.Tropicbird
