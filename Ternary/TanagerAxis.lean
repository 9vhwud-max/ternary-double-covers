import Ternary.TanagerRebate

/-! A parent can force extra payments in several different sections. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle
open Hazel (sumCuts cut_add cut_mul mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem capped (h : Double L) (a : C L 0=0) (b : C L 1=5)
    (c : C L 2=11) (s : Fin 7) : Xi L s≤3 := by
  classical
  by_cases k : Xi L s≤3
  · exact k
  have v (i) (d : i≠s) : Xi L i=0 := by
    have u := sum_two_le (Xi L) d
    rw [sum_Xi,b] at u
    have := Xi_no_one h a i
    omega
  have q (i) : 2≤sumI (Hazel.tax L i)+2*(if i=s then 1 else 0) := by
    by_cases t : i=s
    · rw [ite_eq_left t]; omega
    have := Hazel.tax_row h (v i t); omega
  have u := sumI_mono q
  rw [Wagtail.p_one,sumI_add,sumI_mul,sumI_delta] at u
  have := Hazel.tax_total h
  omega

def budget (L : List (Box 7)) := 231*C L 0+198*C L 1+148*C L 2+72*C L 3

theorem edge_sum (L : List (Box 7)) : sumI (atAxis L)=budget L := by
  change sumCuts edgeFee L = _
  unfold edgeFee budget
  rw [cut_add,cut_add,cut_mul,cut_mul,cut_mul]
  unfold sumCuts
  rw [all_axes,all_axes,all_axes]
  simp only [Nat.reduceAdd]
  omega

theorem edge7 (h : Double L) :
    4158≤budget L ∧
    (C L 0=0 → C L 1=5 → C L 2=11 → 4218≤budget L) ∧
    (C L 0=2 → C L 1=2 → 4242≤budget L) ∧
    (C L 0=2 → C L 1=4 → 4194≤budget L) := by
  refine ⟨?_,?_,?_,?_⟩
  · have u := sumI_mono fun i => (rebate h i).1
    rw [Wagtail.p_one,edge_sum] at u; omega
  · intro a b c
    have u := sumI_mono fun i => (rebate h i).2.1 a (capped h a b c i)
    rw [sumI_add,Wagtail.p_one,sumI_mul,sum_Xi,b,edge_sum] at u
    omega
  · intro a b
    have m (i) : Xi L i≤2 := by
      have x := sumI_ge (Xi L) i; rw [sum_Xi,b] at x; exact x
    have u := sumI_mono fun i => ((rebate h i).2.2 a).1 (m i)
    rw [Wagtail.p_one,edge_sum] at u; omega
  · intro a b
    have u := sumI_mono fun i => ((rebate h i).2.2 a).2
    rw [Wagtail.p_one,sumI_add,edge_sum,sumI_mul,sum_Xi,b] at u
    omega

end Ternary.Tanager
