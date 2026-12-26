import Ternary.ZosteropsSections

/-! Simultaneous payment by induction over the clean directions. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua

theorem covered (h : Double L) (hp : Common L J c) (hj : J.Nodup) : Covered L J c := by
  suffices aux : ∀ n, ∀ {J : List (Fin d)} {v : Window d}, J.length=n →
      Common L J v → J.Nodup → Covered L J v from aux J.length rfl hp hj
  intro n
  induction n with
  | zero =>
    intro J v he _ _
    have ht := simple h J v
    rw [he,Nat.zero_mul] at ht
    simp only [Covered,he,refund,Nat.zero_mul]; omega
  | succ n ih =>
    intro J v he hp hj
    by_cases hz : room J (storm L) v=0
    · have ht := spent_cap L J v
      rw [hz,Nat.mul_zero] at ht
      simpa only [Covered,quiet,hz,ite_true,Nat.mul_zero,Nat.add_zero,Nat.mul_one,
        Nat.eq_zero_of_le_zero ht] using no_spill h hp hj hz
    by_cases hn : n=0
    · have ht := pay_one h (J:=J) (by omega) v
      have hl : J.length=1 := by omega
      simpa only [Paid,Covered,Skua.debit,quiet,hz,ite_false,hl,show refund 1=0 by decide,
        Nat.mul_zero,Nat.add_zero,Nat.zero_mul] using ht
    have hx := all_cuts hj he (Nat.pos_of_ne_zero hn) (c:=v) (L:=L)
      (fun i hi z => ih (by rw [List.length_erase_of_mem hi,he];omega)
        (section_common hp hj hi z) (hj.erase _))
    have ht := cost h hj he (Nat.pos_of_ne_zero hz)
    rw [he] at hx ht
    simp only [Covered,he,quiet,hz,ite_false,Nat.mul_zero,Nat.add_zero]
    rw [refund,reserve]
    grind

end Ternary.Zosterops
