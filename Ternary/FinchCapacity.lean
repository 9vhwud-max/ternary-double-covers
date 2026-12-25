import Ternary.FinchLoose

/-! A necessary inequality on the labelled rank-two and rank-three supports in all dimensions. -/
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

theorem positive_budget (H : Hub L s o) (D : Distinct i j k) (a : 0 < Xij L i j) :
    Budget L s o i j k := by
  by_cases q : Xij L i k = 0
  · by_cases r : Xij L j k = 0
    · exact single_budget H ⟨D,q,r⟩ a
    · exact fork_budget D q a (by omega) s o
  by_cases r : Xij L j k = 0
  · rw [flip12]
    have t : 0 < Xij L j i := by rw [Xij_symm]; exact a
    exact fork_budget ⟨D.1.symm,D.2.2,D.2.1⟩ r t (by omega) s o
  apply budget_of
  rw [net_zero L s o (i:=i) (j:=j) (k:=k) (fun e => q e.2),
    net_zero L s o (i:=j) (j:=i) (k:=k) (fun e => r e.2),
    net_zero L s o (i:=i) (j:=k) (k:=j) (fun e => by omega)]
  exact Nat.zero_le _

def pay (L : List (Box d)) (s i j k : Fin d) :=
  if i≠j ∧ i≠k ∧ j≠k then price L s i j k else 0

theorem budget (H : Hub L s o) (i j k : Fin d) :
    Six (net L s o) i j k ≤ 2*pay L s i j k := by
  unfold pay
  by_cases D : Distinct i j k
  · rw [ite_eq_left (show i≠j ∧ i≠k ∧ j≠k from D)]
    change Budget L s o i j k
    by_cases a : Xij L i j = 0
    · by_cases b : Xij L i k = 0
      · by_cases c : Xij L j k = 0
        · exact loose_budget H ⟨D.1,D.2.1,D.2.2,a,b,c⟩
        rw [flip12,flip23]
        exact positive_budget H ⟨D.2.2,D.1.symm,D.2.1.symm⟩ (by omega)
      rw [flip23]
      exact positive_budget H ⟨D.2.1,D.1,D.2.2.symm⟩ (by omega)
    exact positive_budget H D (by omega)
  have z (i j k : Fin d) (h : ¬ Distinct i j k) :
      net L s o i j k=0 := net_zero L s o fun t => h t.1
  have a := z i j k D
  unfold Distinct at D z
  have := z j i k (by grind); have := z i k j (by grind)
  have := z k i j (by grind); have := z j k i (by grind); have := z k j i (by grind)
  unfold Six; omega

theorem capacity (H : Hub L s o) :
    3*plane (want s) ≤ 3*plane (seen L s)+sumT (pay L s) := by
  have p := monoT (F:=fun i j k => Six (net L s o) i j k)
    (G:=fun i j k => 2*pay L s i j k) (budget H)
  rw [Myrtle.mulT,six_total] at p
  have := net_gross H
  omega

theorem triangle_sum (H : Hub L s o) :
    24*d*d+12 ≤ 36*d+3*plane (seen L s)+sumT (pay L s) := by
  have := capacity H; have h := demand_sum s
  rw [Nat.mul_assoc] at h ⊢
  omega

end Ternary.Finch
