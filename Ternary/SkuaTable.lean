import Ternary.HeronBound
import Ternary.TiliaRate
import Ternary.TiliaSmall

/-! A numerical budget for a quiet grid in each dimension. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

/-- Extra cost of a nonempty quiet grid, before charging its siblings. -/
def extra : Nat → Nat
  | 1 => 606
  | 2 => 888
  | 3 => 2664
  | 4 => 7992
  | 5 => 9024
  | 6 => 7680
  | _ => 0

def reserve : Nat → Nat
  | 0 => 606
  | n+1 => reserve n + 2*extra n

theorem extra_zero {n : Nat} (h : 7 ≤ n) : extra n = 0 := by
  unfold extra; split <;> omega

theorem reserve_cap (n : Nat) : reserve n ≤ 58400 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases e : 7 ≤ n
    · rwa [reserve,extra_zero e,Nat.mul_zero,Nat.add_zero]
    have r : ∀ i : Fin 7, reserve (i.val+1) ≤ 58400 := by decide
    exact r ⟨n,by omega⟩

open Tilia

theorem quiet_table {n m t : Nat} (h : Atlas n m t) :
    182*(6*t) ≤ n * (81*(2^n*m) + extra n) := by
  have hm := h.size_upper
  by_cases e : n ≤ 6
  · have q := h.budget (.inl e)
    have a : allowance n m ≤ 2 := by unfold allowance; (repeat' split) <;> omega
    have b : n ≤ 3 → allowance n m ≤ 1 := by
      intro; unfold allowance; (repeat' split) <;> omega
    have c : n ≤ 2 → allowance n m = 0 := by
      intro; unfold allowance; (repeat' split) <;> omega
    have w : n=3 → m=6 → t≤18 := by
      rintro rfl rfl
      have v := h.rate.1
      rw [show Tilia.fee (6-2)=9 by decide] at v
      omega
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [extra] <;> omega
  rw [extra_zero (by omega),Nat.add_zero]
  by_cases g : n = 7
  · subst n
    by_cases r : m ≤ 12
    · have q := h.budget (.inr r)
      have a : allowance 7 m ≤ 2 := by unfold allowance; (repeat' split) <;> omega
      omega
    have q := h.rate.1
    rcases (show m=13 ∨ m=14 by omega) with rfl|rfl
    · rw [show Tilia.fee (13-2) = 9 by decide] at q; omega
    · rw [show Tilia.fee (14-2) = 13 by decide] at q; omega
  have hh := h.sharp
  by_cases r : n = 8
  · subst n; omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 9 ≤ n by omega))
  omega

end Ternary.Skua
