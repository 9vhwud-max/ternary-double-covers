import Ternary.MurreLines

/-! Linear pressure inside exact covers, with logarithmic overhead in the number of boxes. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

/-- Allow three new coordinates per eight original ones,
with one extra coordinate for the leading factor three. -/
def rooms (n : Nat) := (3*n+7)/8

theorem volume_fit (n : Nat) : 3^n ≤ 2^n * 3^(rooms n) := by
  have h : (3^n)^8 ≤ (2^n * 3^(rooms n))^8 := by
    have e : 3*n ≤ rooms n * 8 := by unfold rooms;omega
    calc
      _ = 243^n * 3^(3*n) := by
        rw [show 243 = 3^5 by decide,← Nat.pow_mul 3 5 n,← Nat.pow_add,← Nat.pow_mul]
        congr 1;omega
      _ ≤ (2^8)^n * 3^(rooms n * 8) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 243 ≤ 2^8) _)
          (Nat.pow_le_pow_right (by decide) e)
      _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 8 n,Nat.pow_mul,Nat.pow_mul 3]
  by_cases e : 3^n ≤ 2^n * 3^(rooms n)
  · exact e
  · have := Nat.pow_lt_pow_left (Nat.lt_of_not_ge e) (by decide : 8 ≠ 0)
    omega

theorem capacity {n a : Nat} (p : 2^(n+1)*a ≤ 2 * 3^(n+1)) :
    a ≤ 3^(rooms n+1) := by
  have t : 2^n*a ≤ 3^(n+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc] at p
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by exact Nat.pow_pos (by decide))
  exact Nat.le_trans t (by
    rw [Nat.pow_succ,Nat.pow_succ 3,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (volume_fit n))

theorem actual {n k : Nat} (fit : rooms n ≤ k) :
    ∃ L : List (Box (n+1+(k+1))), Double L ∧ Clean (n+1) (k+1) L ∧
    0 < panelMass (n+1) (k+1) L ∧ panelMass (n+1) (k+1) L ≤ 2 * 3^(n+1) ∧
    quota n n * ((n+1)*panelMass (n+1) (k+1) L) ≤
      population n n * (6*pressure n (k+1) L) := by
  obtain ⟨A,⟨h,e⟩,p,m,z⟩ := Lapwing.main n
  have a := m
  rw [ap_marks A h] at a
  have c := Nat.le_trans (capacity a) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ fit))
  obtain ⟨L,d,t⟩ := realize A k c e
  refine ⟨L,d,clean_panel A h _ _ t,?_⟩
  rw [pressure_eq A h _ _ t,panel_eq A _ _ t]
  exact ⟨p,m,z⟩

theorem uniform_actual (n : Nat) :
    ∃ L : List (Box (n+1+(rooms n+1))), Double L ∧ Clean (n+1) (rooms n+1) L ∧
    0 < panelMass (n+1) (rooms n+1) L ∧
    4725 * ((n+1)*panelMass (n+1) (rooms n+1) L) ≤
      16384 * (6*pressure n (rooms n+1) L) := by
  obtain ⟨A,⟨h,e⟩,p,m,z⟩ := sharp n
  rw [ap_marks A h] at m
  obtain ⟨L,d,t⟩ := realize A (rooms n) (capacity m) e
  refine ⟨L,d,clean_panel A h _ _ t,?_⟩
  rw [pressure_eq A h _ _ t,panel_eq A _ _ t]
  exact ⟨p,z⟩

end Ternary.Murre
