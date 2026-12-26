import Ternary.SkuaCut

/-! Sharing the reserve among the three parallel sections of one grid. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

/-- A grid with no heavy point pays the small exceptional cost.
A grid with heavy points must pay for all its quiet subgrids. -/
def debit (n r : Nat) := if r = 0 then extra n else reserve n*r

theorem debit_sum (n : Nat) (r : Fin 3 → Nat) (h : 0 < sum3 r) :
    sum3 (fun z => debit n (r z)) ≤ debit (n+1) (sum3 r) := by
  have a (i : Fin 3) : debit n (r i) ≤ reserve n * r i + extra n := by
    unfold debit; split <;> omega
  have b (i : Fin 3) (e : r i ≠ 0) : debit n (r i) = reserve n * r i :=
    ite_eq_right e
  have he : debit (n+1) (sum3 r) = (reserve n + 2*extra n)*sum3 r := by
    rw [debit,ite_eq_right (Nat.ne_of_gt h),reserve]
  rw [he,Nat.add_mul]
  have hg := Nat.mul_le_mul_left (2*extra n) h
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  simp only [sum3] at *
  rw [Nat.mul_add,Nat.mul_add]
  rcases (show r 0 ≠ 0 ∨ r 1 ≠ 0 ∨ r 2 ≠ 0 by omega) with t|t|t
  · have := b 0 t; omega
  · have := b 1 t; omega
  · have := b 2 t; omega

def Paid (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  182 * room J (useAt L J) v ≤
    J.length * (81 * room J (countAt L) v + debit J.length (room J (storm L) v))

theorem pay_one (h : Double L) (hj : J.length=1) (c : Window d) : Paid L J c := by
  have hg := simple h J c
  have hu : room J (useAt L J) c ≤ 6 := by
    apply Nat.le_trans (row_le (names J)
      (f:=fun x => useAt L J (stamp J c x)) (g:=fun _ => 2*J.length)
      (fun x => ceiling L J _))
    rw [row_const,names,List.length_map,hj]
    decide
  have ht : 606 ≤ debit 1 (room J (storm L) c) := by
    unfold debit
    rw [show reserve 1=606 by decide,show extra 1=606 by decide]
    split <;> omega
  unfold Paid
  rw [hj] at hg ⊢
  omega

theorem split_bill (hr : 0 < room J (storm L) c)
    (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (p : ∀ z, Paid L (J.erase i) (child c i z)) :
    182 * room J (useAt L (J.erase i)) c ≤
      (J.erase i).length * (81 * room J (countAt L) c + debit J.length (room J (storm L) c)) := by
  have he : (J.erase i).length+1 = J.length := by
    have e := (List.perm_cons_erase hi).length_eq
    rwa [List.length_cons,Eq.comm] at e
  have hu := debit_sum (J.erase i).length (fun z => room (J.erase i) (storm L) (child c i z))
    (by rwa [section_sum hj hi])
  rw [he,section_sum hj hi] at hu
  have ht := Nat.mul_le_mul_left (J.erase i).length hu
  rw [←section_sum hj hi (useAt L (J.erase i)),←section_sum hj hi (countAt L)]
  have t0 := p 0; have t1 := p 1; have t2 := p 2
  unfold Paid at t0 t1 t2
  unfold sum3 at ht ⊢
  simp only [Nat.mul_add] at t0 t1 t2 ht ⊢
  omega

end Ternary.Skua
