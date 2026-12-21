import Ternary.RoundPlusFinal
/-! In islands with simple, early holes the set of transverse
stars is rigid. Positive windows lie in a single ternary fibre. -/
namespace Ternary.Active.Refine.Foot.Offset.High
open Chart Lower Corner Cascade Toll Toll.Contact RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem ternary_mask (g : Fin d → Nat) (s : Fin d → Cut)
    (K : Window d → Nat) (cap : ∀ x, K x ≤ 1)
    (loc : ∀ x, K x ≠ 0 → ∀ k, if g k = 0 then axis x k = s k else axis x k ≠ none) :
    census 1 1 K ≤ 3 ^ sumI g := by
  induction d with
  | zero => exact cap ()
  | succ n ih =>
    let P (x : Window n) := max (max (K (none,x)) (K (some 0,x)))
      (max (K (some 1,x)) (K (some 2,x)))
    have small (x : Window n) : P x ≤ 1 := by
      have := cap (none,x); have := cap (some 0,x)
      have := cap (some 1,x); have := cap (some 2,x)
      unfold P; omega
    have sub (x : Window n) (p : P x ≠ 0) (k : Fin n) :
        if g k.succ = 0 then axis x k = s k.succ else axis x k ≠ none := by
      obtain ⟨u,b⟩ : ∃ u : Cut, K (u,x) ≠ 0 := by
        apply Classical.byContradiction
        intro a
        have z (u : Cut) : K (u,x) = 0 := Classical.byContradiction fun q => a ⟨u,q⟩
        simp [P,z] at p
      exact loc (u,x) b k.succ
    have t := ih (fun k => g k.succ) (fun k => s k.succ) P small sub
    rw [sumI,Nat.pow_add,census]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ t)
    rw [←census_mul]
    apply census_mono
    intro x
    by_cases h : g 0 = 0
    · have fixed (u : Cut) : u ≠ s 0 → K (u,x) = 0 := by
        intro n
        apply Classical.byContradiction
        intro b
        have a := loc (u,x) b 0
        rw [ite_eq_left h] at a
        exact n a
      have h0 := fixed none; have h1 := fixed (some 0)
      have h2 := fixed (some 1); have h3 := fixed (some 2)
      rw [h,Nat.pow_zero,Nat.one_mul]
      unfold P
      cases hs : s 0 with
      | none => simp [hs] at h1 h2 h3; omega
      | some v =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with e|e|e <;> subst v <;>
          simp [hs] at h0 h1 h2 h3 <;> omega
    have z : K (none,x) = 0 := by
      apply Classical.byContradiction
      intro b
      have a := loc (none,x) b 0
      rw [ite_eq_right h] at a
      exact a rfl
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 3 ≤ 3^(g 0) from
      Nat.pow_le_pow_right (show 0<3 by decide) (show 1 ≤ g 0 by omega)))
    unfold P; omega



theorem only (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (n : K x ≠ 0) (z : count L x = 0)
    (g : serves L j x) (p : serves L k x) : j=k := by
  have y := point_lower (fun x => K x * multiple L x) x
  change _ ≤ subtotal K (multiple L) at y
  have t : crowd L x < 2 := by
    rw [m,show K x=1 by have := s.binary x; omega,Nat.one_mul] at y
    simp [multiple,z] at y; omega
  apply Classical.byContradiction; intro neq
  have b (l) : (if l=j then 1 else 0) + (if l=k then 1 else 0) ≤ vote L x l := by
    by_cases u : l=j
    · subst l; simp [vote,g,neq]
    by_cases v : l=k
    · subst l; simp [vote,p,u]
    simp [u,v]
  have v := sumI_mono b
  rw [sumI_add,sumI_delta,sumI_delta] at v
  unfold crowd at t; omega

theorem star (h : Double L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0)
    (n : K x ≠ 0) (z : count L x = 0) (g : serves L j x) : axis x j = none := by
  have same (k) (odd : field L k x % 2 = 1) (eq : rank L k = rank L j) : k=j :=
    only s m n z ⟨⟨odd,fun l p => by rw [eq]; exact g.1.2 l p⟩,axis x k,by rw [put_back,z]⟩ g
  obtain ⟨k,ax,od⟩ := Cascade.starred h z
  rcases Nat.eq_or_lt_of_le (g.1.2 k od) with eq|lt
  · rw [←same k od eq.symm,ax]
  have one : many L (rank L) j x = 1 := by
    have eq : (fun u => if rank L u = rank L j then field L u x%2 else 0) =
        (fun u => if u=j then 1 else 0) := by
      funext u
      by_cases uj : u=j
      · simp [uj,g.1.1]
      rw [ite_eq_right uj]; split
      · have : field L u x % 2 ≠ 1 := fun t => uj (same u t (by assumption))
        omega
      rfl
    change sumI (fun u => if rank L u = rank L j then field L u x%2 else 0) = 1
    rw [eq,sumI_delta]
  have la : Late L x := ⟨j,g.1,one,k,od,lt⟩
  have y := point_lower (fun x => K x * lateHole L x) x
  change _ ≤ subtotal K (lateHole L) at y
  simp [b,lateHole,emptyAt,z,late,la] at y
  contradiction

def frozen (L : List (Box d)) (x : Window d) (k : Fin d) :=
  axis x k = none ∧ ¬ serves L k x

theorem rigid (h : Double L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0)
    (n : K x ≠ 0) (k : Fin d) : frozen L x k ↔ frozen L a k := by
  have not_s (y j) (u : K y ≠ 0) (g : serves L j y) (ne : j ≠ k) (ax : axis y k = none) :
      ¬ serves L k y := by
    intro r
    obtain ⟨v,z⟩ := r.2
    have e := star h s m b (by rw [s.closed _ _ r]; exact u) z (keep r v)
    rw [axis_put_self] at e
    rw [e,←ax,put_back] at z
    exact ne (only s m u z g r)
  have path := s.connected x n
  induction path with
  | here => rfl
  | @step y j _ p v ih =>
    rw [s.closed _ _ p] at n
    apply Iff.trans _ (ih n)
    by_cases e : j=k
    · subst k; simp [frozen,p,keep p v]
    have q := keep p v
    have u : K (put y j v) ≠ 0 := by rw [s.closed _ _ p]; exact n
    exact ⟨fun t => by
      have z := t.1
      rw [axis_put_other _ _ _ _ e] at z
      exact ⟨z,not_s _ _ n p e z⟩,
      fun t => by
        have z : axis (put y j v) k = none := by rw [axis_put_other _ _ _ _ e,t.1]
        exact ⟨z,not_s _ _ u q e z⟩⟩

theorem occupied_cap (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0) :
    subtotal K (occupied L) ≤ 243 := by
  let g j := if frozen L a j then 0 else component L i j
  have t : sumI g ≤ 5 := Nat.le_trans
    (sumI_mono (fun j => (show g j ≤ component L i j by unfold g; split <;> omega))) (w i)
  refine Nat.le_trans (ternary_mask g (axis a) _ ?_ ?_)
    (Nat.pow_le_pow_right (by decide) t)
  · intro y; have := s.binary y; unfold occupied; split <;> simp [this]
  intro y ny k
  have n : K y ≠ 0 := fun e => by simp [e] at ny
  by_cases f : frozen L a k
  · simp [g,f,((rigid h s m b n k).mpr f).1,f.1]
  simp only [g,ite_eq_right f]
  split
  · exact s.fixed y n k (by assumption)
  intro ax
  have p : serves L k y := Classical.byContradiction (fun p => f ((rigid h s m b n k).mp ⟨ax,p⟩))
  obtain ⟨v,z⟩ := p.2
  have e := star h s m b (by rw [s.closed _ _ p]; exact n) z (keep p v)
  rw [axis_put_self] at e
  rw [e,←ax,put_back] at z
  simp [occupied,z] at ny

end Ternary.Active.Refine.Foot.Offset.High
