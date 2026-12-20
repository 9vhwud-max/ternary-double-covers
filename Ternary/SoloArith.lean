import Ternary.IslandBudget

/-! Factorization for disjoint supports and a selector inequality
for singleton counts. Both use integer counts only. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
variable {d : Nat}

theorem independent {A : Fin d → Prop} {f g : Window d → Nat}
    (p : ∀ i, ¬A i → ∀ x u, f (put x i u) = f x)
    (q : ∀ i, A i → ∀ x u, g (put x i u) = g x) :
    4^d * subtotal f g = census 1 1 f * census 1 1 g := by
  induction d with
  | zero => simp [subtotal,census]
  | succ d ih =>
    have h (u : Cut) :
        4^d * subtotal (fun x : Window d => f (u,x)) (fun x => g (u,x)) =
        census 1 1 (fun x : Window d => f (u,x)) * census 1 1 (fun x : Window d => g (u,x)) :=
      ih (A:=fun i => A i.succ) (fun i a x v => p i.succ a (u,x) v)
        (fun i a x v => q i.succ a (u,x) v)
    have a := h none; have b := h (some 0); have c := h (some 1); have e := h (some 2)
    by_cases m : A 0
    · have fixed (u : Cut) (x : Window d) : g (u,x) = g (none,x) := q 0 m (none,x) u
      simp only [subtotal,census,Nat.one_mul,census_add,fixed,Nat.pow_succ] at a b c e ⊢
      grind
    have fixed (u : Cut) (x : Window d) : f (u,x) = f (none,x) := p 0 m (none,x) u
    simp only [subtotal,census,Nat.one_mul,census_add,fixed,Nat.pow_succ] at a b c e ⊢
    grind

private theorem amgm (a b : Nat) : 4*a*b ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with h|h <;> obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h <;>
    rw [hc] <;> grind

theorem top_solo {n I H : Nat} (pos : 0 < n) (S W : Fin n → Nat)
    (rate : ∀ i, S i * (sumI S - S i) ≤ I * W i)
    (cap : sumI W ≤ 2*H) :
    ∃ k, 4*(sumI S - S k) ≤ 8*I+H := by
  apply Classical.byContradiction
  intro no
  let r := 8*I+H+1
  have big (i : Fin n) : r ≤ 4*(sumI S - S i) :=
    Nat.lt_of_not_le (fun t => no ⟨i,t⟩)
  have row (i) : r * S i ≤ (4*I) * W i := by
    have a := Nat.mul_le_mul_right (S i) (big i)
    rw [Nat.mul_assoc,Nat.mul_comm (sumI S - S i)] at a
    rw [Nat.mul_assoc]
    exact Nat.le_trans a (Nat.mul_le_mul_left 4 (rate i))
  have a := sumI_mono row
  rw [sumI_mul,sumI_mul] at a
  have bound := Nat.le_trans a (Nat.mul_le_mul_left (4*I) cap)
  have low : r ≤ 4*sumI S := Nat.le_trans (big ⟨0,pos⟩) (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))
  have sq := Nat.le_trans (Nat.mul_le_mul_left r low)
    (by rw [Nat.mul_left_comm r 4]; exact Nat.mul_le_mul_left 4 bound :
      r*(4*sumI S) ≤ 4*(4*I*(2*H)))
  have l : (8*I+H)*(8*I+H) < r*r :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  have a := amgm (8*I) H
  grind

end Ternary.Active.Refine.Cascade.Outer
