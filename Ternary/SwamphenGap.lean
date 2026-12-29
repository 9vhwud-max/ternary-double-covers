import Ternary.SwamphenUnits

/-! A proper subtotal of at most k cells misses at least one part in two to the k. -/
namespace Ternary.Swamphen
open Lower Chart
set_option maxHeartbeats 4240000
set_option maxRecDepth 4246

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith
open Broadwing Duskywing
theorem gap (k : Nat) (n : total L (adj b)≤k) (g : total L (headcount b)<2^d) :
    2^k*total L (headcount b)+2^d ≤ 2^k*2^d := by
  induction k generalizing L with
  | zero =>
    have u (c) (m : c∈L) : headcount b c=0 := by
      apply null_end
      intro v
      have t := member (adj b) m
      rw [show adj b c=1 by simp [adj,v]] at t
      omega
    rw [Sittella.sum_eq u,total_const]
    simp
  | succ k ih =>
    by_cases w : ∃ c∈L, live b c ∧ k+1<Saltator.depth b c
    · obtain ⟨c,m,v,r⟩ := w
      have p := List.perm_cons_erase m
      rw [total_perm p,total_cons,show adj b c=1 by simp [adj,v]] at n
      rw [total_perm p,total_cons] at g ⊢
      have e := ih (L:=L.erase c) (by omega) (by omega)
      have t := small_end v (Nat.le_of_lt r)
      rw [Nat.mul_add,Nat.pow_succ]
      rw [Nat.pow_succ] at t
      simp only [Nat.mul_right_comm (2^k) 2] at t ⊢
      omega
    have r := scale_divides (b:=b) (L:=L) (k+1)
      (fun c m v => Nat.le_of_not_gt fun q => w ⟨c,m,v,q⟩)
    have t := Nat.le_of_dvd
      (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos (k+1))))
      (Nat.dvd_sub (Nat.dvd_mul_left _ _) r)
    omega

end Ternary.Swamphen
