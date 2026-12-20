import Ternary.CrossCenterDefs

/-! Direction-pair obstruction with no component or dimension bound. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)} {C : Fin d → Prop} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

private theorem length (cov : Double L) (p : serves L k x) (z : count L x = 0) :
    allAt k (occupied L) x = 3 := by
  have h := odd_unique cov k x p.1.1
  have u := Adapt.all_ge k (emptyAt L) x (axis x k)
  rw [put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at u
  have e (v) : emptyAt L (put x k v) + occupied L (put x k v) = 1 := by
    simp [emptyAt,occupied]; split <;> simp
  have := e none; have := e (some 0); have := e (some 1); have := e (some 2)
  simp only [allAt,sum4,sum3] at h u ⊢
  omega

theorem center_limit (w : slots C ≤ 3) (e : Issue L C j k x) :
    allAt k (loadC L C) x ≤ 6 := by
  obtain ⟨z,t,p,_⟩ := e
  have row (l) : allAt k (fun y => central L C y l) x ≤ 2 * (if C l then 1 else 0) := by
    by_cases h : C l
    · have no : ¬ serves L l x := fun q => missing t q h
      have b := voice x p z l
      have a := rival_component p l
      have r : component L k l ≤ 1 := by unfold component; split <;> omega
      simp only [central,ite_eq_left h]
      rw [vote,ite_eq_right no] at b
      omega
    simp [central,h,allAt,sum4,sum3]
  have b := sumI_mono row
  rw [sumI_mul] at b
  unfold slots at w
  simp only [allAt,sum4,sum3,loadC,sumI_add] at b ⊢
  omega

private noncomputable def fuel (L : List (Box d)) (C : Fin d → Prop) (x : Window d) :=
  occupied L x * (3 - loadC L C x)

private theorem enough (cov : Double L) (w : slots C ≤ 3) (e : Issue L C j k x) :
    3 ≤ allAt k (fuel L C) x := by
  have r (y) : 3 * occupied L y ≤ fuel L C y + loadC L C y := by
    unfold fuel occupied
    split <;> simp <;> omega
  have h := Adapt.all_le (i:=k) (x:=x) r
  have b := center_limit w e
  have t := length cov e.2.2.1 e.1
  simp only [allAt,sum4,sum3] at h b t ⊢
  omega

private theorem send (s : Island L K a i) (k : Fin d) (M P : Window d → Nat)
    (on : ∀ x, M x ≠ 0 → serves L k x)
    (cost : ∀ x, M x ≠ 0 → 3 ≤ allAt k P x) :
    3 * subtotal K M ≤ subtotal K (fun x => P x * allAt k M x) := by
  let g x := K x * P x
  have row (x) : 3 * (K x * M x) ≤ M x * allAt k g x := by
    by_cases m : M x = 0
    · simp [m]
    have e : allAt k g x = K x * allAt k P x := by
      simp only [allAt,sum4,sum3,g,s.closed x k (on x m),Nat.mul_add]
    rw [e,show 3 * (K x * M x) = M x * (K x * 3) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cost x m))
  have h := census_mono 1 1 row
  rw [census_mul,line_swap] at h
  simpa only [subtotal,g,Nat.mul_assoc] using h

private theorem sums (f : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun k => f k x)) = sumI (fun k => subtotal K (f k)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun k c => K c * f k c)

private theorem center_bill (cov : Double L) (s : Island L K a i) :
    3 * subtotal K (fun x => emptyAt L x * loadC L C x) ≤
    subtotal K (fun x => occupied L x * loadC L C x) := by
  let M k x := emptyAt L x * central L C x k
  have on (k x) (m : M k x ≠ 0) : count L x = 0 ∧ C k ∧ serves L k x := by
    by_cases z : count L x = 0
    · by_cases c : C k
      · exact ⟨z,c,Classical.byContradiction fun p => by simp [M,central,vote,p] at m⟩
      simp [M,central,c] at m
    simp [M,emptyAt,z] at m
  have bound (k x) : allAt k (M k) x ≤ central L C x k := by
    by_cases p : C k ∧ serves L k x
    · rw [show central L C x k = 1 by simp [central,p.1,vote,p.2]]
      apply Nat.le_trans _ (odd_unique cov k x p.2.1.1)
      apply Adapt.all_le
      intro y
      simp only [M,central,ite_eq_left p.1,vote]
      split <;> simp
    have n (v) : M k (put x k v) = 0 := by
      apply Classical.byContradiction; intro m
      obtain ⟨_,c,q⟩ := on _ _ m
      have t := keep q (axis x k)
      rw [put_twice,put_back] at t
      exact p ⟨c,t⟩
    simp [allAt,sum4,sum3,n]
  have row (k) : 3 * subtotal K (M k) ≤
      subtotal K (fun x => occupied L x * central L C x k) := by
    refine Nat.le_trans (send s k (M k) (occupied L) (fun x m => (on k x m).2.2)
      (fun x m => Nat.le_of_eq (length cov (on k x m).2.2 (on k x m).1).symm)) ?_
    exact census_mono 1 1 (fun x => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound k x)))
  have h := sumI_mono row
  rw [sumI_mul,←sums M,←sums (fun k x => occupied L x * central L C x k)] at h
  simpa only [M,loadC,sumI_mul] using h

private theorem edge_bill (cov : Double L) (s : Island L K a i) (w : slots C ≤ 3) :
    3 * subtotal K (fun x => sumI (fun k => sent L C j k x)) ≤
    subtotal K (fun x => fuel L C x * loadP L C j x) := by
  have info (k x) (m : sent L C j k x ≠ 0) : Issue L C j k x := by
    apply Classical.byContradiction; intro p; simp [sent,p] at m
  have h := sumI_mono (fun k => send s k (sent L C j k) (fuel L C)
    (fun x m => (info k x m).2.2.1) (fun x m => enough cov w (info k x m)))
  rw [sumI_mul,←sums (sent L C j),←sums (fun k x => fuel L C x * allAt k (sent L C j k) x)] at h
  simpa only [loadP,sumI_mul] using h

private theorem issued (cov : Double L) (z : count L x = 0) (t : loadC L C x = 0) (j : Fin d) :
    1 ≤ sumI (fun k => sent L C j k x) := by
  have e : ∃ k, Issue L C j k x := by
    by_cases v : ∃ k, serves L k x ∧ k ≠ j
    · obtain ⟨k,p,n⟩ := v
      exact ⟨k,z,t,p,fun b => (n b).elim⟩
    obtain ⟨k,p⟩ := live_at cov z
    have eq : k = j := Classical.byContradiction fun n => v ⟨k,p,n⟩
    subst k
    have row (k) : vote L x k = if k=j then 1 else 0 := by
      by_cases h : k=j
      · subst k; simp [vote,p]
      simp [vote,h,show ¬serves L k x from fun a => v ⟨k,a,h⟩]
    exact ⟨j,z,t,p,fun _ => by rw [crowd,funext row,sumI_delta]⟩
  obtain ⟨k,b⟩ := e
  exact Nat.le_trans (by simp [sent,b]) (sumI_ge (fun l => sent L C j l x) k)

private theorem row (cov : Double L) (w : slots C ≤ 3) (j : Fin d) (x : Window d) :
    3 + 3 * ties L C x + occupied L x * loadC L C x + fuel L C x * loadP L C j x ≤
    3 * count L x + excess L C j x + 3 * (emptyAt L x * loadC L C x) +
      3 * sumI (fun k => sent L C j k x) := by
  by_cases z : count L x = 0
  · simp only [fuel,ties,excess,emptyAt,occupied,z,ite_true,Nat.zero_mul,Nat.one_mul]
    by_cases t : loadC L C x = 0
    · have := issued cov z t j; omega
    omega
  have h : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
  have n := central_cap (L:=L) w x
  have g : (3 - loadC L C x) * loadP L C j x ≤
      (3 - loadC L C x) * (loadP L C j x - 1) + (3 - loadC L C x) := by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [fuel,ties,excess,emptyAt,occupied,ite_eq_right z,Nat.zero_mul,Nat.one_mul]
  omega

/-- For every center set, only actual overlaps of the remaining lines
can pay a deficit. Holes with several central axes increase the demand. -/
theorem center_account (cov : Double L) (s : Island L K a i) (w : slots C ≤ 3) (j : Fin d) :
    3 * census 1 1 K + 3 * subtotal K (ties L C) ≤
      3 * subtotal K (count L) + subtotal K (excess L C j) := by
  have h := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (row cov w j x))
  simp only [Nat.mul_add,Nat.mul_left_comm _ 3,Nat.mul_comm _ 3,census_add,census_mul] at h
  have b := center_bill (C:=C) cov s
  have e := edge_bill (j:=j) cov s w
  unfold subtotal at *
  dsimp only at b e
  omega

/-- No cap on SCC size. A vertex cover of size three in each island's
positive intersection graph suffices. -/
theorem vertex_cover (cov : Double L)
    (g : ∀ K a i, Island L K a i → ∃ C, slots C ≤ 3 ∧
      ∀ x, K x ≠ 0 → count L x ≠ 0 → ∀ k l, serves L k x → serves L l x →
        k ≠ l → C k ∨ C l) : 2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro small
  obtain ⟨K,a,i,s,n⟩ := isolate cov small
  change subtotal K (count L) < census 1 1 K at n
  obtain ⟨C,w,r⟩ := g K a i s
  have bound (x) (m : K x ≠ 0) (z : count L x ≠ 0) : loadP L C i x ≤ 1 := by
    by_cases e : ∃ k, allAt k (sent L C i k) x ≠ 0
    · obtain ⟨k,b⟩ := e
      obtain ⟨p,q⟩ := sent_serves b
      have row (l) : allAt l (sent L C i l) x ≤ if l=k then 1 else 0 := by
        by_cases eq : l=k
        · rw [ite_eq_left eq]; exact sent_unit cov _ _
        have no : allAt l (sent L C i l) x = 0 := by
          apply Classical.byContradiction; intro t
          obtain ⟨u,v⟩ := sent_serves t
          exact (r x m z l k u p eq).elim v q
        simp [no]
      have h := sumI_mono row
      rw [sumI_delta] at h
      exact h
    have h (k) : allAt k (sent L C i k) x = 0 := Classical.byContradiction fun t => e ⟨k,t⟩
    simp [loadP,h,sumI_zero]
  have zero (x) : K x * excess L C i x = 0 := by
    by_cases m : K x = 0
    · simp [m]
    by_cases z : count L x = 0
    · simp [excess,occupied,z]
    simp [excess,Nat.sub_eq_zero_of_le (bound x m z)]
  have e : subtotal K (excess L C i) = 0 := by
    unfold subtotal; rw [funext zero,census_const,Nat.zero_mul]
  have h := center_account cov s w i
  omega


/-! Removing three axes per component suffices if the residual arrows
admit a strict order. Only arrows visible in an island are needed. -/

def Forward (L : List (Box d)) (K : Window d → Nat) (C : Fin d → Prop) (r : Fin d → Nat) :=
  ∀ k l, Used L K k → Used L K l → ¬ C k → ¬ C l → k ≠ l →
    (r k < r l ∧ ¬ changes L l k) ∨ (r l < r k ∧ ¬ changes L k l)

private def FirstOut (L : List (Box d)) (C : Fin d → Prop) (r : Fin d → Nat)
    (k : Fin d) (x : Window d) :=
  count L x = 0 ∧ loadC L C x = 0 ∧ serves L k x ∧ ∀ l, serves L l x → r k ≤ r l

private noncomputable def firstOut (L : List (Box d)) (C : Fin d → Prop) (r : Fin d → Nat)
    (k : Fin d) (x : Window d) := if FirstOut L C r k x then 1 else 0

private theorem first_issue {r : Fin d → Nat} (p : FirstOut L C r k x) :
    ∃ l, Issue L C l k x := by
  by_cases h : ∃ l, k ≠ l
  · obtain ⟨l,e⟩ := h
    exact ⟨l,p.1,p.2.1,p.2.2.1,fun b => (e b).elim⟩
  have a (l) : vote L x l = if l=k then 1 else 0 := by
    have t : k=l := Classical.byContradiction fun n => h ⟨l,n⟩
    subst l; simp [vote,p.2.2.1]
  exact ⟨k,p.1,p.2.1,p.2.2.1,fun _ => by rw [crowd,funext a,sumI_delta]⟩

private theorem start_out (cov : Double L) (z : count L x = 0) (b : loadC L C x = 0)
    (r : Fin d → Nat) : 1 ≤ sumI (fun k => firstOut L C r k x) := by
  have pick (n : Nat) (e : ∃ k, serves L k x ∧ r k = n) : ∃ k, FirstOut L C r k x := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨k,p,eq⟩ := e
      by_cases h : ∃ l, serves L l x ∧ r l < r k
      · obtain ⟨l,q,a⟩ := h
        exact ih (r l) (by omega) ⟨l,q,rfl⟩
      exact ⟨k,z,b,p,fun l q => Nat.le_of_not_lt fun v => h ⟨l,q,v⟩⟩
  obtain ⟨j,p⟩ := live_at cov z
  obtain ⟨k,q⟩ := pick (r j) ⟨j,p,rfl⟩
  exact Nat.le_trans (by simp [firstOut,q]) (sumI_ge (fun t => firstOut L C r t x) k)

private theorem forward_unit (cov : Double L)
    {r : Fin d → Nat} (f : Forward L K C r) (m : K x ≠ 0) :
    sumI (fun k => allAt k (firstOut L C r k) x) ≤ 1 := by
  let B k := allAt k (firstOut L C r k) x
  have src (k) (b : B k ≠ 0) : ∃ v, FirstOut L C r k (put x k v) := by
    apply Classical.byContradiction; intro no
    have e (v) : ¬ FirstOut L C r k (put x k v) := fun t => no ⟨v,t⟩
    simp [B,allAt,sum4,sum3,firstOut,e] at b
  have info (k) (b : B k ≠ 0) : serves L k x ∧ ¬ C k := by
    obtain ⟨v,p⟩ := src k b
    have t := keep p.2.2.1 (axis x k)
    rw [put_twice,put_back] at t
    exact ⟨t,missing p.2.1 p.2.2.1⟩
  have back (k l) (b : B k ≠ 0) (c : B l ≠ 0) (a : r l < r k) : changes L k l := by
    obtain ⟨v,z,_,q,t⟩ := src k b
    have p := (info k b).1
    have u := (info l c).1
    refine ⟨x,v,p.1.1,?_⟩
    intro e
    have o : field L l (put x k v) % 2 = 1 := by have := u.1.1; omega
    have eq := Nat.le_antisymm (p.1.2 l u.1.1) (u.1.2 k p.1.1)
    have h : serves L l (put x k v) :=
      ⟨⟨o,fun j g => by rw [←eq]; exact q.1.2 j g⟩,axis _ l,by rw [put_back,z]⟩
    exact Nat.not_le_of_lt a (t l h)
  by_cases e : ∃ k, B k ≠ 0
  · obtain ⟨k,b⟩ := e
    obtain ⟨p,n⟩ := info k b
    have row (l) : B l ≤ if l=k then 1 else 0 := by
      by_cases eq : l=k
      · subst l; rw [ite_eq_left rfl]
        refine Nat.le_trans (Adapt.all_le ?_) (odd_unique cov k x p.1.1)
        intro y
        by_cases t : FirstOut L C r k y
        · simp [firstOut,t,emptyAt,t.1]
        simp [firstOut,t]
      have a : B l = 0 := by
        apply Classical.byContradiction; intro c
        obtain ⟨q,t⟩ := info l c
        rcases f l k ⟨x,m,q⟩ ⟨x,m,p⟩ t n eq with h|h
        · exact h.2 (back k l b c h.1)
        exact h.2 (back l k c b h.1)
      simp [a]
    have h := sumI_mono row
    rw [sumI_delta] at h; exact h
  have h : B = fun _ => 0 := funext fun k => Classical.byContradiction fun b => e ⟨k,b⟩
  change sumI B ≤ 1
  rw [h,sumI_zero]; decide

theorem ordered_island (cov : Double L) (s : Island L K a i)
    {r : Fin d → Nat} (w : slots C ≤ 3) (f : Forward L K C r) :
    census 1 1 K + subtotal K (ties L C) ≤ subtotal K (count L) := by
  let M := firstOut L C r
  let D x := sumI (fun k => M k x)
  let Q x := sumI (fun k => allAt k (M k) x)
  have info (k x) (m : M k x ≠ 0) : FirstOut L C r k x := by
    apply Classical.byContradiction; intro p; simp [M,firstOut,p] at m
  have edge := sumI_mono (fun k => send s k (M k) (fuel L C)
    (fun x m => (info k x m).2.2.1) (fun x m => by
      obtain ⟨_,p⟩ := first_issue (info k x m); exact enough cov w p))
  rw [sumI_mul,←sums M,←sums (fun k x => fuel L C x * allAt k (M k) x)] at edge
  simp only [sumI_mul] at edge
  have row (x) : K x * (3 + 3 * ties L C x + occupied L x * loadC L C x + fuel L C x * Q x) ≤
      K x * (3 * count L x + 3 * (emptyAt L x * loadC L C x) + 3 * D x) := by
    by_cases m : K x = 0
    · simp [m]
    apply Nat.mul_le_mul_left
    by_cases z : count L x = 0
    · simp only [fuel,ties,emptyAt,occupied,z,ite_true,Nat.zero_mul,Nat.one_mul]
      by_cases t : loadC L C x = 0
      · have a : 1 ≤ D x := start_out cov z t r; omega
      omega
    have h : count L x % 4 + 2*carry L x = 2 := carry_formula cov x
    have n := central_cap (L:=L) w x
    have b : Q x ≤ 1 := forward_unit cov f m
    have g : (3 - loadC L C x) * Q x ≤ 3 - loadC L C x := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3 - loadC L C x) b
    simp only [fuel,ties,emptyAt,occupied,ite_eq_right z,Nat.zero_mul,Nat.one_mul]
    omega
  have h := census_mono 1 1 row
  simp only [Nat.mul_add,Nat.mul_left_comm _ 3,Nat.mul_comm _ 3,census_add,census_mul] at h
  have b := center_bill (C:=C) cov s
  unfold subtotal at *
  dsimp only [Q,D] at h edge b
  omega

/-- Componentwise deletion to a strict order. The centers may differ
from one SCC to another. No bound on the number or size of SCCs. -/
theorem feedback_three (cov : Double L)
    (order : ∀ i, ∃ (C : Fin d → Prop) (r : Fin d → Nat), slots C ≤ 3 ∧
      ∀ k l, rank L k = rank L i → rank L l = rank L i → ¬ C k → ¬ C l → k ≠ l →
        (r k < r l ∧ ¬ changes L l k) ∨ (r l < r k ∧ ¬ changes L k l)) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro small
  obtain ⟨K,a,i,s,n⟩ := isolate cov small
  obtain ⟨C,r,w,h⟩ := order i
  have f : Forward L K C r := fun k l u v => h k l (same_rank s u) (same_rank s v)
  change subtotal K (count L) < census 1 1 K at n
  have := ordered_island cov s w f
  omega

end Ternary.Active.Refine.Cascade.Crossing
