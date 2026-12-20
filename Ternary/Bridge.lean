import Ternary.BridgePrice
import Ternary.ActiveStar
import Ternary.Crossing

/-!
# Combining the pure and cluster witnesses

At a positive window each nonintense productive line sends 5/3 units
to every intense one through that window. This leaves enough in reserve
even on a nonintense line whose zero has two owners.
-/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d} {c : Window d}

noncomputable def bridgeFlag (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if strained L i c ∧ cluster L c i then 1 else 0

noncomputable def bridgeCount (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => bridgeFlag L i c))

noncomputable def jointFlag (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if pure L i c ∧ cluster L c i then 1 else 0

noncomputable def jointCount (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => jointFlag L i c))

private theorem cold_empty (h : Double L) (hi : serves L i c) (z : count L c = 0)
    (no : ¬ intense L i c) : hot L c = 0 := by
  classical
  have zero (j) : extra L j c = 0 := by
    apply ite_eq_right
    intro hj
    have one := unique_one h z hj
    have ne : j ≠ i := by intro e; subst j; exact no hj
    have row (u) : (if u=j then 1 else 0) + (if u=i then 1 else 0) ≤ vote L c u := by
      by_cases e : u=j
      · subst u; simp [ne,vote,hj.1]
      by_cases f : u=i
      · subst u; simp [e,vote,hi]
      simp [e,f]
    have s := sumI_mono row
    rw [sumI_add,sumI_delta,sumI_delta] at s
    change 1+1 ≤ crowd L c at s
    omega
  simp [hot,zero,sumI_zero]

private theorem cold_contact (hi : serves L i c) (no : ¬ intense L i c) :
    hot L c + 1 ≤ crowd L c := by
  classical
  have row (j) : extra L j c + (if j=i then 1 else 0) ≤ vote L c j := by
    by_cases e : j=i
    · subst j; simp [vote,hi,extra,no]
    simpa [e] using part L j c
  have hs := sumI_mono row
  rw [sumI_add,sumI_delta] at hs
  exact hs

private theorem hot_le (L : List (Box d)) (c : Window d) :
    hot L c ≤ crowd L c := sumI_mono (fun j => part L j c)



noncomputable def bill (L : List (Box d)) (i : Fin d) (c : Window d) :=
  (3+single L c)*pay L i c + 5*(hot L c * vote L c i)

noncomputable def receipts (L : List (Box d)) (i : Fin d) (c : Window d) :=
  3*(count L c * pay L i c) + 5*(crowd L c * extra L i c) + 30*bridgeFlag L i c

theorem bridge_line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (bill L i) c ≤ allAt i (receipts L i) c := by
  classical
  by_cases hi : serves L i c
  · obtain ⟨a,za⟩ := hi.2
    have odd := line_carry L c i
    rw [hi.1.1] at odd
    have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
      carry_formula h _
    have hm : allAt i (count L) c % 4 = 2 := by
      have := hc none
      have := hc (some 0)
      have := hc (some 1)
      have := hc (some 2)
      simp only [allAt,sum4,sum3] at *
      omega
    have q := joint_count (keep hi a)
    have p := pressure _ (keep hi a) za
    have t := w i
    have ep : allAt i (crowd L) (put c i a) = allAt i (crowd L) c := by
      simp only [allAt,sum4,sum3,put_twice]
    rw [ep] at p
    have cap : allAt i (crowd L) c ≤ 10+2*crowd L (put c i a) := by omega
    have split : (extra L i c = 0 ∧
        (crowd L (put c i a) = 1 → allAt i (crowd L) c ≤ 8) ∧
        hot L (put c i a) = 0 ∧
        ∀ u, hot L (put c i u)+1 ≤ crowd L (put c i u)) ∨
        (extra L i c = 1 ∧ crowd L (put c i a) = 1 ∧
        ∀ u, hot L (put c i u) ≤ crowd L (put c i u)) := by
      by_cases ex : intense L i c
      · have he : extra L i c = 1 := ite_eq_left ex
        have hx : intense L i (put c i a) := by
          have ee := (same L i c a).1.trans he
          unfold extra at ee; split at ee <;> grind
        exact .inr ⟨he,unique_one h za hx,fun _ => hot_le _ _⟩
      have he : extra L i c = 0 := ite_eq_right ex
      have no (u : Cut) : ¬ intense L i (put c i u) := by
        intro e
        have ee := (same L i c u).1.trans he
        rw [extra,ite_eq_left e] at ee; contradiction
      refine .inl ⟨he,?_,cold_empty h (keep hi a) za (no a),
        fun u => cold_contact (keep hi u) (no u)⟩
      intro one
      exact Nat.le_of_not_lt (fun bad => ex ⟨hi,bad,a,za,one⟩)
    have hf : extra L i c = 1 → crowd L (put c i a) = 1 →
        triangle (fun u => count L (put c i u)) (fun u => crowd L (put c i u)) →
        11 ≤ allAt i (crowd L) c → allAt i (crowd L) c ≤ 12 →
        allAt i (hot L) c ≤ allAt i (crowd L) c →
        31 ≤ 2*allAt i (crowd L) c + allAt i (hot L) c →
        7 ≤ allAt i (hot L) c → bridgeFlag L i (put c i a) = 1 := by
      intro ex one tri lo up he cost cut
      have hh : intense L i (put c i a) := ⟨keep hi a,by rw [ep]; omega,
        a,by simp only [put_twice,za,one,and_self]⟩
      have eh : allAt i (hot L) (put c i a) = allAt i (hot L) c := by
        simp only [allAt,sum4,sum3,put_twice]
      apply ite_eq_left
      refine ⟨⟨keep hi a,za,one,by omega,?_⟩,za,one,hh,by omega,
        allAt i (crowd L) c - 4,allAt i (hot L) c - 4,?_⟩
      · simpa only [put_twice] using tri
      · omega
    have s := bridge_numeric (fun u => count L (put c i u)) (fun u => pay L i (put c i u))
      (fun u => crowd L (put c i u)) (fun u => single L (put c i u))
      (fun u => hot L (put c i u)) (fun u => bridgeFlag L i (put c i u)) a (extra L i c)
      (fun u => weight w (keep hi u)) (fun _ => rfl) (on_line h i c) hm za cap split hf
    have vote1 (u) : vote L (put c i u) i = 1 := ite_eq_left (keep hi u)
    have fee (u) := (same L i c u).1
    rw [Nat.mul_comm (extra L i c)] at s
    simp only [allAt,sum4,sum3,bill,receipts,vote1,fee,Nat.mul_one,Nat.add_mul,Nat.mul_add] at s ⊢
    omega
  have no (u : Cut) : ¬serves L i (put c i u) := by
    intro e
    apply hi
    simpa only [put_twice,put_back] using keep e (axis c i)
  simp [allAt,sum4,sum3,bill,pay,vote,no]


theorem bridge_bound (h : Double L) (w : Five L) :
    6*4^d + 2*census 1 1 (single L) ≤ 6*(2^d * L.length) + bridgeCount L := by
  have e (i : Fin d) : census 1 1 (bill L i) ≤ census 1 1 (receipts L i) := by
    have s := census_mono 1 1 (bridge_line h w i)
    rw [average,average] at s
    omega
  have s := sumI_mono e
  rw [←census_sumI 1 1 (bill L),←census_sumI 1 1 (receipts L)] at s
  have t := Nat.add_le_add (census_mono 1 1 (bonus_reserve h)) s
  rw [←census_add,←census_add] at t
  have out : (fun c => (3+single L c)*reserve L c + sumI (fun i => bill L i c)) =
      fun c => 60*(3+single L c) + 5*(hot L c * crowd L c) := by
    funext c
    unfold bill
    rw [sumI_add,sumI_mul,sumI_mul,sumI_mul,←Nat.add_assoc,←Nat.mul_add,pooled w,
      Nat.mul_comm _ 60]
    rfl
  have incoming : (fun c => 3*(count L c * reserve L c) + sumI (fun i => receipts L i c)) =
      fun c => 3*(60*count L c) + 5*(hot L c * crowd L c) +
        30*sumI (fun i => bridgeFlag L i c) := by
    funext c
    unfold receipts
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_mul,sumI_mul,
      ←Nat.add_assoc,←Nat.add_assoc,←Nat.mul_add,←Nat.mul_add,pooled w,
      Nat.mul_comm _ 60,Nat.mul_comm (hot L c)]
    rfl
  rw [out,incoming,census_add,census_add,census_add,census_mul,census_add,census_const,
    census_mul,census_mul,census_mul,census_count,census_mul] at t
  rw [show (1+3*1 : Nat) = 4 by decide] at t
  unfold bridgeCount
  omega

private theorem split_bridge (h : Double L) (w : Five L) (c : Window d) :
    sumI (fun i => bridgeFlag L i c) + occupied L c * late L c ≤
      sumI (fun i => jointFlag L i c) + late L c := by
  classical
  by_cases hl : Late L c
  · have b : sumI (fun i => bridgeFlag L i c) ≤ emptyAt L c := by
      apply Nat.le_trans _ (flag_sum L c)
      apply sumI_mono
      intro i
      unfold bridgeFlag
      split
      · next he => exact Nat.le_of_eq (Eq.symm (ite_eq_left he.1))
      · exact Nat.zero_le _
    simp only [late,ite_eq_left hl,Nat.mul_one]
    by_cases hz : count L c = 0 <;> simp [emptyAt,occupied,hz] at b ⊢ <;> omega
  have he (i : Fin d) : bridgeFlag L i c ≤ jointFlag L i c := by
    unfold bridgeFlag
    split
    · next ha =>
      exact Nat.le_of_eq (Eq.symm (ite_eq_left ⟨pure_of_early h w ha.1 hl,ha.2⟩))
    · exact Nat.zero_le _
  simpa [late,hl] using sumI_mono he

/-- The very same lines are now both pure and in a cluster. -/
theorem joint_bound (h : Double L) (w : Five L) :
    54*4^d + 7*census 1 1 (single L) ≤ 54*(2^d * L.length) + 9*jointCount L := by
  have a := census_mono 1 1 (split_bridge h w)
  rw [census_add,census_add] at a
  change bridgeCount L + census 1 1 (fun c => occupied L c * late L c) ≤
    jointCount L + census 1 1 (late L) at a
  have b := census_mono 1 1 (late_single L)
  have l := late_occupied h w
  have s := bridge_bound h w
  omega

theorem pure_cluster (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ c i, pure L i c ∧ cluster L c i := by
  classical
  apply Classical.byContradiction
  intro no
  have zero (c : Window d) (i : Fin d) : jointFlag L i c = 0 :=
    ite_eq_right (fun h => no ⟨c,i,h⟩)
  have z : jointCount L = 0 := by
    simp [jointCount,zero,sumI_zero,census_const]
  have hs := joint_bound h w
  have ht := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (show 0<2 by decide) (n:=d))
  rw [← Nat.mul_pow] at ht
  change 2^d * L.length < 4^d at ht
  omega

end Ternary.Active.Refine
