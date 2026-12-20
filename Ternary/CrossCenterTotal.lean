import Ternary.CrossCenterResult

/-! Sum the ordered-pair tests, charging only actual crossings of
directions that are used by this island. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

noncomputable def member (L : List (Box d)) (K : Window d → Nat) (j : Fin d) :=
  if Used L K j then 1 else 0

noncomputable def arc (L : List (Box d)) (K : Window d → Nat) (j k : Fin d) :=
  if Used L K j ∧ Used L K k ∧ j ≠ k then 1 else 0

noncomputable def primary (L : List (Box d)) (i j : Fin d) (x : Window d) :=
  if 0 < count L x ∧ serves L j x ∧ ∃ u, Lone L i j (put x j u) then 1 else 0

noncomputable def primaries (L : List (Box d)) (i : Fin d) (x : Window d) :=
  sumI (fun j => primary L i j x)

noncomputable def paidPair (L : List (Box d)) (K : Window d → Nat)
    (j k : Fin d) (x : Window d) := arc L K j k * pairWeight L K j k x

noncomputable def tiePair (L : List (Box d)) (K : Window d → Nat)
    (j k : Fin d) (x : Window d) := arc L K j k * ties L (pairCenter L K j k) x

noncomputable def aggregate (F : Fin d → Fin d → Window d → Nat) (x : Window d) :=
  sumI (fun j => sumI (fun k => F j k x))

noncomputable def ceiling (L : List (Box d)) (i : Fin d) (x : Window d) :=
  primaries L i x * ((crowd L x - 1) * (5 - crowd L x))

theorem arc_total (w : width L K = 5) :
    sumI (fun j => sumI (arc L K j)) = 20 := by
  have row (j) : sumI (arc L K j) = 4 * member L K j := by
    by_cases p : Used L K j
    · have eq (k) : arc L K j k + (if k=j then 1 else 0) = member L K k := by
        by_cases e : k=j
        · subst k; simp [arc,member,p]
        simp [arc,member,p,Ne.symm e,e]
      have h := congrArg sumI (funext eq)
      rw [sumI_add,sumI_delta] at h
      change sumI (arc L K j) + 1 = width L K at h
      rw [member,ite_eq_left p]; omega
    have z (k) : arc L K j k = 0 := by simp [arc,p]
    simp [funext z,member,p,sumI_zero]
  rw [funext row,sumI_mul,show sumI (member L K) = 5 from w]

private theorem limit (s : Island L K a i) (m : K x ≠ 0) (j : Fin d) :
    sumI (fun k => paidPair L K j k x) ≤
      primary L i j x * ((crowd L x - 1) * (5 - crowd L x)) := by
  let E := primary L i j x * (5 - crowd L x)
  have row (k) : paidPair L K j k x + E * (if k=j then 1 else 0) ≤ E * vote L x k := by
    by_cases n : j=k
    · subst k
      by_cases r : serves L j x
      · simp [paidPair,arc,vote,r]
      simp [paidPair,arc,primary,E,r]
    rw [ite_eq_right (Ne.symm n),Nat.mul_zero,Nat.add_zero]
    by_cases p : Pairing L K j k x
    · obtain ⟨u,_,_,_,l,_⟩ := pair_witness s m n p
      obtain ⟨h,t⟩ := pair_serves p
      have q : primary L i j x = 1 := ite_eq_left ⟨p.1,h,u,l⟩
      simp [paidPair,pairWeight,p,E,q,vote,t,arc,n,
        show Used L K j from ⟨x,m,h⟩,show Used L K k from ⟨x,m,t⟩]
    simp [paidPair,pairWeight,p]
  have e := sumI_mono row
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,sumI_mul] at e
  change _ + E ≤ E * crowd L x at e
  have id : primary L i j x * ((crowd L x - 1) * (5 - crowd L x)) =
      E * crowd L x - E := by
    rw [Nat.mul_comm (crowd L x - 1),← Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
  rw [id]; omega

theorem aggregate_bound (s : Island L K a i) (m : K x ≠ 0) :
    aggregate (paidPair L K) x ≤ ceiling L i x := by
  apply Nat.le_trans (sumI_mono (limit s m))
  unfold ceiling primaries
  simp only [Nat.mul_comm (primary L i _ x),sumI_mul]
  exact Nat.le_of_eq (Nat.mul_comm _ _)

theorem point_cap (L : List (Box d)) (i : Fin d) (x) :
    ceiling L i x ≤ 12 * occupied L x := by
  have t : primaries L i x ≤ crowd L x := by
    apply sumI_mono; intro j
    by_cases s : serves L j x
    · simp [primary,vote,s]; split <;> omega
    simp [primary,vote,s]
  by_cases z : count L x = 0
  · simp [ceiling,primaries,primary,z,sumI_zero]
  rw [occupied,ite_eq_right z,ceiling]
  by_cases h : 5 ≤ crowd L x
  · simp [Nat.sub_eq_zero_of_le h]
  rcases (show crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨
      crowd L x = 3 ∨ crowd L x = 4 by omega) with e|e|e|e|e <;> rw [e] <;> omega

theorem aggregate_sum (K : Window d → Nat) (F : Fin d → Fin d → Window d → Nat) :
    sumI (fun j => sumI (fun k => subtotal K (F j k))) = subtotal K (aggregate F) := by
  unfold subtotal aggregate
  simp only [←sumI_mul,census_sumI]

theorem total_pairs (cov : Double L) (s : Island L K a i) (w : width L K = 5) :
    60 * census 1 1 K + 3 * subtotal K (aggregate (tiePair L K)) ≤
      60 * subtotal K (count L) + subtotal K (ceiling L i) := by
  have one (j k) :
      (3 * census 1 1 K) * arc L K j k + 3 * subtotal K (tiePair L K j k) ≤
        (3 * subtotal K (count L)) * arc L K j k + subtotal K (paidPair L K j k) := by
    by_cases h : Used L K j ∧ Used L K k ∧ j ≠ k
    · simpa only [paidPair,tiePair,subtotal,arc,ite_eq_left h,Nat.one_mul,Nat.mul_one] using
        pair_account cov s (Nat.le_of_eq w) h.1 h.2.1 h.2.2
    simp [paidPair,tiePair,subtotal,arc,h,census_const]
  have h := sumI_mono (fun j => sumI_mono (one j))
  simp only [sumI_add,sumI_mul] at h
  rw [arc_total w,aggregate_sum K (tiePair L K),aggregate_sum K (paidPair L K)] at h
  have lim : subtotal K (aggregate (paidPair L K)) ≤ subtotal K (ceiling L i) := by
    unfold subtotal; apply census_mono; intro y
    by_cases m : K y = 0
    · simp [m]
    exact Nat.mul_le_mul_left _ (aggregate_bound s m)
  omega

end Ternary.Active.Refine.Cascade.Crossing
