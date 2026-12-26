import Ternary.ZosteropsJoint

/-! Reserving part of the carry for each heavy incidence. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


/-- Integral rebate chosen for the two cases in the joint ticket argument. -/
def rebate : Nat → Nat
  | 1 => 252
  | 2 => 388
  | 3 => 1198
  | 4 => 3663
  | 5 => 4189
  | 6 => 3600
  | _ => 0

def refund : Nat → Nat
  | 0 => 0
  | n+1 => refund n + rebate n

theorem rebate_zero {n : Nat} (h : 7 ≤ n) : rebate n = 0 := by
  unfold rebate; split <;> omega

theorem prices (n : Nat) :
    4*rebate n ≤ 2*extra n ∧
    4*(n+2)*rebate n + extra n ≤ 2*(n+2)*extra n := by
  by_cases he : 7 ≤ n
  · simp [rebate_zero he,extra_zero he]
  have e : ∀ i : Fin 7, 4*rebate i.val ≤ 2*extra i.val ∧
      4*(i.val+2)*rebate i.val + extra i.val ≤ 2*(i.val+2)*extra i.val := by decide
  exact e ⟨n,by omega⟩

theorem stable {n : Nat} (he : 7 ≤ n) :
    reserve n = 58314 ∧ refund n = 13290 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hb : 7 ≤ n
    · rw [reserve,refund,extra_zero hb,rebate_zero hb]
      have := ih hb
      omega
    have : n=6 := by omega
    subst n
    decide

theorem growing (n t : Nat) (h : n+2 ≤ t) :
    4*t*rebate n + extra n ≤ 2*t*extra n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have p := prices n
  have hp := Nat.mul_le_mul_left k p.1
  rw [hk]
  grind

end Ternary.Zosterops
