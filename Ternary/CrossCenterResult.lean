import Ternary.CrossCenter
import Ternary.CrossCenterPair

namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

theorem pair_account (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (u : Used L K j) (v : Used L K k) (ne : j ≠ k) :
    3 * census 1 1 K + 3 * subtotal K (ties L (pairCenter L K j k)) ≤
      3 * subtotal K (count L) + subtotal K (pairWeight L K j k) := by
  have z : slots (pairCenter L K j k) ≤ 3 := by
    have := pair_slots u v ne; omega
  have e (y) : K y * excess L (pairCenter L K j k) j y = K y * pairWeight L K j k y := by
    by_cases m : K y = 0
    · simp [m]
    rw [pair_excess cov m ne]
  have h := center_account cov s z j
  unfold subtotal at h ⊢; rw [funext e] at h; exact h

theorem forced_pair (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (loss : subtotal K (count L) < census 1 1 K)
    (u : Used L K j) (v : Used L K k) (ne : j ≠ k) :
    ∃ y, K y ≠ 0 ∧ Pairing L K j k y ∧ loadC L (pairCenter L K j k) y ≤ 2 ∧
      crowd L y ≤ 4 := by
  apply Classical.byContradiction
  intro no
  have e (y) : K y * pairWeight L K j k y = 0 := by
    by_cases m : K y = 0
    · simp [m]
    by_cases p : Pairing L K j k y
    · have := pair_crowd m ne p
      have t : 5 ≤ crowd L y := Nat.le_of_not_lt fun h => no ⟨y,m,p,by omega,by omega⟩
      simp [pairWeight,p,Nat.sub_eq_zero_of_le t]
    simp [pairWeight,p]
  have z : subtotal K (pairWeight L K j k) = 0 := by
    rw [subtotal,funext e,census_const,Nat.zero_mul]
  have := pair_account cov s w u v ne; omega

theorem complete (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (loss : subtotal K (count L) < census 1 1 K)
    (u : Used L K j) (v : Used L K k) (ne : j ≠ k) : changes L j k := by
  obtain ⟨_,m,p,_⟩ := forced_pair cov s w loss u v ne
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := pair_witness s m ne p
  exact h

theorem require_five (cov : Double L) (five : Five L) (small : L.length < 2^d) :
    ∃ i, sumI (component L i) = 5 ∧
      ∀ j k, rank L j = rank L i → rank L k = rank L i → j ≠ k → changes L j k := by
  obtain ⟨K,a,i,s,n⟩ := isolate cov small
  change subtotal K (count L) < census 1 1 K at n
  have b := width_bound s
  have w := five i
  have h := at_least_five cov s n
  have full (j) (r : rank L j = rank L i) : Used L K j := by
    apply Classical.byContradiction
    intro no
    have t (l) : (if Used L K l then 1 else 0) + (if l=j then 1 else 0) ≤
        component L i l := by
      by_cases u : l=j
      · subst l; simp [no,component,same_component r.symm]
      by_cases v : Used L K l
      · simp [u,v,component,same_component (same_rank s v).symm]
      simp [u,v]
    have e := sumI_mono t
    rw [sumI_add,sumI_delta] at e
    change width L K + 1 ≤ sumI (component L i) at e; omega
  exact ⟨i,by omega,fun j k r p ne =>
    complete cov s (Nat.le_trans b w) n (full j r) (full k p) ne⟩

end Ternary.Active.Refine.Cascade.Crossing
