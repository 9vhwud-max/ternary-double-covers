import Ternary.FoldBitsCount

namespace Ternary.Span
open Chart Lower
variable {α : Type} {D : List α} {p : α → Fin 5 → Fin 3}


def L (D : List α) (p : α → Fin 5 → Fin 3) (r : Fin 5) := total D fun t => lone (mask p t) r
def Q (D : List α) (p : α → Fin 5 → Fin 3) (r : Fin 5) := total D fun t => privatePair (mask p t) r

/-- L, Q and P respectively count singleton, private and shared free sets,
starting at each cyclic index. -/
structure Poly (l q p : Fin 5 → Nat) : Prop where
  size : sumI l + sumI q + sumI p = 6
  vertices : ∀ i, l i % 2 = 0
  privateEven : ∀ i, l i = 0 → l (i+1) = 0 → q i % 2 = 0
  sharedEven : ∀ i, l i = 0 → l (i+3) = 0 → p i % 2 = 0
  rows : ∀ i, 4 ≤ l i + l (i+1) + l (i+3) + 2*(q i + p i + p (i+3))

def rules (a : Fin 5 → Bool) :=
  (sumI (cap a) = 4 ∨ sumI (cap a) = 6 ∨ sumI (cap a) = 8) → ∀ r,
    (ok a r = true → lone a r = 0 → lone a (r+1) = 0 → a (r+3) = false →
      a r = true ∧ a (r+1) = true) ∧
    (ok a r = true → lone a r = 0 → lone a (r+3) = 0 → a (r+1) = false →
      a r = true ∧ a (r+3) = true) ∧
    (core a r).toNat = (if ok a r && a r && a (r+3) then 1 else 0) ∧
    cap a r = 2 * (lone a r + lone a (r+1) + lone a (r+3) +
      2*(privatePair a r + (core a r).toNat + (core a (r+3)).toNat))

set_option synthInstance.maxSize 4096 in
private theorem tab (a) : rules a := by
  apply byMask;unfold rules;decide +kernel

private theorem left : ∀ i j k : Fin 3,
    (i=0 → j=0 → k=0 → False) →
    (decide (k=0) = false → decide (i=0) = true ∧ decide (j=0) = true) →
    (match1 i 1 * match1 j 1 * match1 k 1 + match1 i 1 * match1 j 1 * match1 k 2) % 2 =
      (if decide (i=0) && decide (j=0) then 1 else 0) % 2 := by decide +kernel

private theorem right : ∀ i j k : Fin 3,
    (i=0 → j=0 → k=0 → False) →
    (decide (j=0) = false → decide (i=0) = true ∧ decide (k=0) = true) →
    (match1 i 1 * match1 j 1 * match1 k 1 + match1 i 1 * match1 j 2 * match1 k 1) % 2 =
      (if decide (i=0) && decide (k=0) then 1 else 0) % 2 := by decide +kernel

private theorem zero {r} (h : L D p r = 0) {t : α} (m : t ∈ D) : lone (mask p t) r = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (below (f:=fun v => lone (mask p v) r) m) (Nat.le_of_eq h))

theorem Odd.sizes (h : Odd D p) (sz : D.length=6) :
    sumI (L D p) = cnt D p 6 ∧ sumI (Q D p) = cnt D p 4 ∧ sumI (pairs D p) = cnt D p 8 := by
  have eq {f g : α → Nat} (m : ∀ t ∈ D, f t = g t) : total D f = total D g :=
    Nat.le_antisymm (total_le _ _ _ fun t a => Nat.le_of_eq (m t a))
      (total_le _ _ _ fun t a => Nat.le_of_eq (m t a).symm)
  unfold L Q pairs cnt
  simp only [sumI_swap]
  exact ⟨eq (fun _ a => (h.regular sz a).2.1),eq (fun _ a => (h.regular sz a).2.2.1),
    eq (fun _ a => (h.regular sz a).2.2.2.1)⟩

theorem Odd.poly (h : Odd D p) (sz : D.length=6) : Poly (L D p) (Q D p) (pairs D p) := by
  have a : (1:Fin 3)=1 ∨ (1:Fin 3)=2 := .inl rfl
  have b : (2:Fin 3)=1 ∨ (2:Fin 3)=2 := .inr rfl
  refine ⟨?_,h.single sz,?_,?_,?_⟩
  · obtain ⟨u,v,w⟩ := h.sizes sz
    have := h.bounds sz
    omega
  · intro r l m
    have even : total D (fun t => hit p r 1 1 1 t + hit p r 1 1 2 t) % 2 = 0 := by
      rw [total_plus];have := h r _ _ _ a a a;have := h r _ _ _ a a b;omega
    apply Eq.trans _ even
    symm
    unfold Q;apply modTotal; intro t mt
    have u := (tab _ (h.regular sz mt).1 r).1
    by_cases v : ok (mask p t) r = true
    · simp only [hit,privatePair,v,ite_true,Bool.true_and]
      exact left (p t r) (p t (r+1)) (p t (r+3)) (by intro z y x;simp [ok,mask,z,y,x] at v) (u v (zero l mt) (zero m mt))
    simp [hit,privatePair,v]
  · intro r l m
    have even : total D (fun t => hit p r 1 1 1 t + hit p r 1 2 1 t) % 2 = 0 := by
      rw [total_plus];have := h r _ _ _ a a a;have := h r _ _ _ a b a;omega
    apply Eq.trans _ even
    symm
    unfold pairs;apply modTotal;intro t mt
    have u := (tab _ (h.regular sz mt).1 r).2
    rw [u.2.1]
    by_cases v : ok (mask p t) r = true
    · simp only [hit,v,ite_true,Bool.true_and]
      exact right (p t r) (p t (r+1)) (p t (r+3)) (by intro z y x;simp [ok,mask,z,y,x] at v) (u.1 v (zero l mt) (zero m mt))
    simp [hit,v]
  intro r
  have le := total_le D _ _ (fun t mt => Nat.le_of_eq (tab _ (h.regular sz mt).1 r).2.2.2)
  simp only [total_plus,total_scale] at le
  unfold L Q pairs
  have := row h.complete r;omega

end Ternary.Span
