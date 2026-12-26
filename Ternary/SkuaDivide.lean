import Ternary.SkuaDebit

/-! Summing the section bounds over every deleted direction. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem paid (h : Double L) (hp : Common L J c) (hj : J.Nodup) : Paid L J c := by
  suffices aux : ∀ n, ∀ {J : List (Fin d)} {c : Window d}, J.length = n →
      Common L J c → J.Nodup → Paid L J c from aux J.length rfl hp hj
  intro n
  induction n with
  | zero =>
    intro J v he _ _
    have t := simple h J v
    rw [he,Nat.zero_mul] at t
    unfold Paid
    omega
  | succ n ih =>
    intro J v he hp hj
    by_cases hq : room J (storm L) v = 0
    · unfold Paid
      rw [debit,ite_eq_left hq]
      exact no_spill h hp hj hq
    by_cases hn : n=0
    · exact pay_one h (by omega) v
    let rhs := 81 * room J (countAt L) v + debit J.length (room J (storm L) v)
    have hp' (i : Fin d) (hi : i∈J) :
        182 * room J (useAt L J) v ≤ 182 * room J (fun w => 2 * live L w i) v + n * rhs := by
      have hl : (J.erase i).length=n := by rw [List.length_erase_of_mem hi,he];omega
      have ht := split_bill (Nat.pos_of_ne_zero hq) hj hi
        (fun z => ih hl (section_common hp hj hi z) (hj.erase _))
      rw [hl] at ht
      rw [restore hi L v,Nat.mul_add]
      exact Nat.add_le_add_left ht _
    have hx := total_le J _ _ hp'
    rw [total_const,total_plus,total_scale,←render,total_const] at hx
    change 182 * room J (useAt L J) v ≤ J.length * rhs
    apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
    rw [he] at hx ⊢
    grind

/-- The number of heavy windows, not their total multiplicity, pays
a uniform surcharge in arbitrarily many directions. -/
theorem local_cost (h : Double L) (hp : Common L J c) (hj : J.Nodup) :
    182 * room J (useAt L J) c ≤ (81 * J.length + 1092) * room J (countAt L) c +
      (58400 * J.length) * room J (storm L) c := by
  have ht := paid h hp hj
  unfold Paid debit at ht
  split at ht
  · by_cases he : 7 ≤ J.length
    · rw [extra_zero he,Nat.add_zero] at ht
      grind
    · have ha := Nat.le_trans (simple h J c)
        (Nat.mul_le_mul_right _ (show J.length ≤ 6 by omega))
      rw [Nat.add_mul]
      omega
  · have hr := Nat.mul_le_mul_left J.length
      (Nat.mul_le_mul_right (room J (storm L) c) (reserve_cap J.length))
    grind

end Ternary.Skua
