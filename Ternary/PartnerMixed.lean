import Ternary.MixedFiberProfile

/-! The holes of Mixed.U retain their odd directions even if more
boxes are permitted off the mask. Only one position on a line cannot
support a nonzero discarded contribution. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
attribute [local instance] eachCut

private def fit (j : Fin 5) (x : Window 5) :=
  let n := allAt j (mask U) x
  let p := allAt j fast x
  2*n ≠ p+2 ∨ (3 ≤ n ∧ (p=4 ∨ p=6))

set_option maxHeartbeats 1300000 in
private theorem fit0 : ∀ a b c d : Cut, fit 0 (none,a,b,c,d,()) := by
  unfold fit
  decide +kernel

set_option maxHeartbeats 1300000 in
private theorem fit1 : ∀ a b c d : Cut, fit 1 (a,none,b,c,d,()) := by
  unfold fit
  decide +kernel

set_option maxHeartbeats 1300000 in
private theorem fit2 : ∀ a b c d : Cut, fit 2 (a,b,none,c,d,()) := by
  unfold fit
  decide +kernel

set_option maxHeartbeats 1300000 in
private theorem fit3 : ∀ a b c d : Cut, fit 3 (a,b,c,none,d,()) := by
  unfold fit
  decide +kernel

set_option maxHeartbeats 1300000 in
private theorem fit4 : ∀ a b c d : Cut, fit 4 (a,b,c,d,none,()) := by
  unfold fit
  decide +kernel

private theorem line_shape (x : Window 5) (j : Fin 5) :
    2*allAt j (mask U) x = allAt j (count B) x + 2 →
      3 ≤ allAt j (mask U) x ∧ (allAt j (count B) x=4 ∨ allAt j (count B) x=6) := by
  have tab : fit j (put x j none) := by
    rcases x with ⟨a,b,c,d,e,⟨⟩⟩
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact fit0 b c d e
    · exact fit1 a c d e
    · exact fit2 a b d e
    · exact fit3 a b c e
    exact fit4 a b c d
  rw [count_eq]
  have eq (f : Window 5 → Nat) : allAt j f (put x j none) = allAt j f x := by
    simp only [allAt,sum4,sum3,put_twice]
  simp only [fit,eq] at tab
  exact fun a => tab.resolve_left (fun z => z a)

theorem triangleSix (X : Window 5 → Nat) (A : ∀ x, mask U x = 1 → X x = count B x)
    (x : Window 5) (j : Fin 5) (e : allAt j (count B) x = 6) : allAt j X x = 6 := by
  have same (u) := A _ (((wholeLine x j).mpr e).1 u)
  simp only [allAt,sum4,sum3,same]
  exact e

private theorem fullAgreement (X : Window 5 → Nat)
    (A : ∀ x, mask U x = 1 → X x = count B x)
    (D : ∀ i x u, 2*(X (put x i u) - count B (put x i u)) ≤
      allAt i (fun y => X y - count B y) x)
    (x : Window 5) (j : Fin 5) (n : 3 ≤ allAt j (mask U) x) :
    allAt j X x = allAt j (count B) x := by
  have w (u) : mask U (put x j u) ≤ 1 ∧
      (mask U (put x j u) = 1 → X (put x j u) = count B (put x j u)) ∧
      2 * (X (put x j u) - count B (put x j u)) ≤
        allAt j (fun y => X y - count B y) x ∧
      count B (put x j u) ≤ X (put x j u) := by
    refine ⟨by unfold mask; cases U (put x j u) <;> decide,A _,D _ _ _,?_⟩
    by_cases e : mask U (put x j u) = 1
    · exact Nat.le_of_eq (A _ e).symm
    have bound := Nat.le_trans (nesting (put x j u)).1 (nesting (put x j u)).2
    have one : mask U (put x j u) ≤ 1 := by unfold mask; cases U (put x j u) <;> decide
    rw [count_eq,fast]; omega
  have a := w none; have b := w (some 0); have c := w (some 1); have d := w (some 2)
  simp only [allAt,sum4,sum3] at n a b c d ⊢
  omega

theorem exactField (X : Window 5 → Nat) (A : ∀ x, mask U x = 1 → X x = count B x)
    (D : ∀ i x u, 2*(X (put x i u) - count B (put x i u)) ≤
      allAt i (fun y => X y - count B y) x)
    (Z : ∀ i x, allAt i X x % 4 = 2 → allAt i (fun y => if X y = 0 then 1 else 0) x ≤ 1)
    (x : Window 5) (hx : mask U x = 1) (hx0 : count B x = 0) (j : Fin 5) :
    allAt j X x % 4 = 2 ↔ allAt j (count B) x = 6 := by
  refine ⟨?_,fun p => by rw [triangleSix X A x j p]⟩
  intro odd
  have v := Z j x odd
  have lower (y) : count B y ≤ 2 * mask U y := by
    rw [count_eq,fast]
    have := Nat.le_trans (nesting y).1 (nesting y).2
    omega
  have upper (y) : 2 * mask U y ≤ count B y + 2 * (if X y = 0 then 1 else 0) := by
    have one : mask U y ≤ 1 := by unfold mask; cases U y <;> decide
    by_cases a : mask U y = 1
    · rw [A _ a]
      rcases zero_or_two y with h|h <;> rw [h] <;> simp <;> omega
    omega
  have eq : 2*allAt j (mask U) x = allAt j (count B) x + 2 := by
    obtain ⟨a,b,c,_,_,e⟩ := arrange (fun _ => 0) (axis x j)
    unfold allAt at v ⊢
    rw [←e,put_back] at v
    rw [←e,←e,put_back]
    have := lower (put x j a); have := lower (put x j b); have := lower (put x j c)
    have := upper (put x j a); have := upper (put x j b); have := upper (put x j c)
    have := A x hx
    simp only [show X x = 0 by omega,ite_true] at v
    omega
  obtain ⟨n,p⟩ := line_shape x j eq
  rw [fullAgreement X A D x j n] at odd
  omega

end Ternary.Active.Refine.Foot.Mixed
