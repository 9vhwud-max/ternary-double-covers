import Ternary.FinchCapital

/-! Eliminate all rank-three labels at the cost of a single linear term. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

def value3 (L : List (Box d)) (s i j k : Fin d) :=
  let a := Xij L i j
  let b := Xij L i k
  let c := Xij L j k
  capital (present a+present b+present c) (a+b+c)
    (mark s i j a+mark s i k b+mark s j k c)

def stock (L : List (Box d)) (s i j k : Fin d) :=
  if i≠j ∧ i≠k ∧ j≠k then value3 L s i j k else 0

theorem mark_le (s : Fin d) (h : i≠j) (a : Nat) : mark s i j a ≤ present a := by
  have t : base s i+base s j≤1 := by unfold base; grind
  exact Nat.le_trans (Nat.mul_le_mul_right _ t) (Nat.le_of_eq (Nat.one_mul _))

theorem stock_works (L : List (Box d)) (s i j k : Fin d) :
    5*pay L s i j k ≤ stock L s i j k+12*size3 L i j k := by
  unfold pay stock size3
  split
  · next h =>
      unfold price value3
      apply reserve_cap
      have := mark_le s h.1 (Xij L i j); have := mark_le s h.2.1 (Xij L i k)
      have := mark_le s h.2.2 (Xij L j k)
      omega
  · decide

theorem capital_bound (H : Hub L s o) :
    15*plane (want s) ≤ 15*plane (seen L s)+sumT (stock L s)+72*C L 3 := by
  have p := monoT (F:=fun i j k => 5*pay L s i j k)
    (G:=fun i j k => stock L s i j k+12*size3 L i j k) (stock_works L s)
  rw [Myrtle.mulT,Myrtle.addT,Myrtle.mulT,size_total] at p
  have := capacity H
  omega

theorem stock12 (L : List (Box d)) (s i j k : Fin d) :
    value3 L s i j k = value3 L s j i k := by
  simp only [value3,Xij_symm L j i,mark_rev s j i]
  congr 1 <;> omega

theorem stock23 (L : List (Box d)) (s i j k : Fin d) :
    value3 L s i j k = value3 L s i k j := by
  simp only [value3,Xij_symm L k j,mark_rev s k j]
  congr 1 <;> omega

end Ternary.Finch
