import Ternary.FoldBits

namespace Ternary.Span
open Chart Lower
variable {α : Type} {D : List α} {p : α → Fin 5 → Fin 3}


def cnt (D : List α) (p : α → Fin 5 → Fin 3) (n : Nat) :=
  total D fun t => if sumI (cap (mask p t)) = n then 1 else 0

def lone (a : Fin 5 → Bool) (r : Fin 5) : Nat :=
  if ok a r && a r && !(a (r+1)) && !(a (r+3)) then 1 else 0

def privatePair (a : Fin 5 → Bool) (r : Fin 5) : Nat :=
  if ok a r && a r && a (r+1) then 1 else 0

def regular (a : Fin 5 → Bool) :=
  (sumI (cap a) = 4 ∨ sumI (cap a) = 6 ∨ sumI (cap a) = 8) ∧
  sumI (lone a) = (if sumI (cap a) = 6 then 1 else 0) ∧
  sumI (privatePair a) = (if sumI (cap a) = 4 then 1 else 0) ∧
  sumI (fun r => (core a r).toNat) = (if sumI (cap a) = 8 then 1 else 0) ∧
  ∀ r, cap a r ≠ 1 ∧ (sumI (cap a) ≠ 6 → cap a r ≠ 2 ∧
      (core a r).toNat = (if ok a r && a r && a (r+3) then 1 else 0))

theorem Odd.regular (h : Odd D p) (sz : D.length=6) {t : α} (m : t ∈ D) :
    Span.regular (mask p t) := by
  have tab : ∀ a, 0 < sumI (cap a) → fixed a = 0 → Span.regular a := by
    apply byMask;unfold Span.regular;decide +kernel
  exact tab _ (h.noIdle sz m) (h.noFixed sz m)

def face4 (g : Fin 3 → Fin 3 → Nat) := g 1 1 + g 1 2 + g 2 1 + g 2 2

private theorem slice4 : ∀ i j k : Fin 3,
    (1+(decide (i=0)).toNat)*(1+(decide (j=0)).toNat)*(1+(decide (k=0)).toNat) ≠ 1 →
    face4 (fun a b => match1 i 1 * match1 j a * match1 k b) % 2 =
      (if decide (i=0) && !(decide (j=0)) && !(decide (k=0)) then 1 else 0) % 2 := by
  decide +kernel

theorem Odd.single (h : Odd D p) (sz : D.length=6) (r) :
    total D (fun t => lone (mask p t) r) % 2 = 0 := by
  let f (t) := face4 (fun j k => hit p r 1 j k t)
  have eq (t) (m : t ∈ D) : f t % 2 = lone (mask p t) r % 2 := by
    have u := ((h.regular sz m).2.2.2.2 r).1
    by_cases v : ok (mask p t) r = true
    · simp only [f,hit,lone,v,ite_true,Bool.true_and]
      simp only [cap,v,ite_true] at u
      exact slice4 _ _ _ u
    simp [f,face4,hit,lone,v]
  rw [← modTotal eq]
  have a : (1:Fin 3)=1 ∨ (1:Fin 3)=2 := .inl rfl
  have b : (2:Fin 3)=1 ∨ (2:Fin 3)=2 := .inr rfl
  have := h r _ _ _ a a a; have := h r _ _ _ a a b
  have := h r _ _ _ a b a; have := h r _ _ _ a b b
  simp only [f,face4,total_plus];omega

theorem evenSum {f : Fin 5 → Nat} (e : ∀ i, f i % 2 = 0) : sumI f % 2 = 0 := by
  have := e 0; have := e 1; have := e 2; have := e 3; have := e 4
  change (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0))))) % 2 = 0
  omega

theorem Odd.singles (h : Odd D p) (sz : D.length=6) : cnt D p 6 % 2 = 0 := by
  have n := evenSum (h.single sz)
  rw [sumI_swap] at n
  unfold cnt
  apply Eq.trans _ n
  apply modTotal; intro t m
  rw [← (h.regular sz m).2.1]

theorem Odd.bounds (h : Odd D p) (sz : D.length=6) :
    cnt D p 4 + cnt D p 6 + cnt D p 8 = 6 ∧ 2*cnt D p 4 + cnt D p 6 ≤ 4 := by
  let w (t) (n : Nat) := if sumI (cap (mask p t)) = n then 1 else 0
  have data (t) (m : t ∈ D) : w t 4 + w t 6 + w t 8 = 1 ∧
      sumI (cap (mask p t)) + 4*w t 4 + 2*w t 6 = 8 := by
    have := (h.regular sz m).1
    unfold w
    rcases this with a|a|a <;> rw [a] <;> decide
  have a := total_le D _ _ (fun t m => Nat.le_of_eq (data t m).1)
  have b := total_le D _ _ (fun t m => Nat.le_of_eq (data t m).1.symm)
  have c := total_le D _ _ (fun t m => Nat.le_of_eq (data t m).2)
  simp only [total_plus,total_scale,total_const,sz] at a b c
  have := lower h.complete
  unfold cnt;unfold w at a b c
  omega

end Ternary.Span
