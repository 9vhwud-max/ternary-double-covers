import Ternary.CrossRisk

/-! The five tests use a common island and a common deficit.
Unused windows and receipts above the cap are *not* discarded. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d}
  {K : Window d → Nat} {a x : Window d}

noncomputable def extra (L : List (Box d)) (K : Window d → Nat) (i j : Fin d)
    (x : Window d) :=
  (1 - allAt j (loneAt L i j) x) * price L (omitOne L K j) x +
  loneAt L i j x * (incomeAt L K j x - 108)

noncomputable def penalty (L : List (Box d)) (K : Window d → Nat) (i j : Fin d)
    (x : Window d) :=
  deepAt L K i j x * (allAt j (returned L (omitOne L K j)) x +
    if sumI (rival L j x) ≤ 3 then 24 else 0)

private theorem unit (cov : Double L) (i j : Fin d) (x : Window d) :
    allAt j (loneAt L i j) x ≤ 1 := by
  by_cases o : field L j x % 2 = 1
  · refine Nat.le_trans (Adapt.all_le ?_) (odd_unique cov j x o)
    intro y
    by_cases e : Lone L i j y
    · simp [loneAt,e,emptyAt,e.1]
    simp [loneAt,e]
  have e (v) : ¬Lone L i j (put x j v) := by
    intro p
    have h := p.2.1
    rw [field_self] at h
    exact o h
  simp [allAt,sum4,sum3,loneAt,e]

private theorem assign (s : Island L K a i) (u : Used L K j) (P : Window d → Nat) :
    subtotal K (fun x => loneAt L i j x * allAt j P x) =
      subtotal K (fun x => P x * allAt j (loneAt L i j) x) := by
  let g x := K x * P x
  have fixed (x) (l : Lone L i j x) (v) : K (put x j v) = K x := by
    by_cases m : K x = 0
    · by_cases b : K (put x j v) = 0
      · exact b.trans m.symm
      obtain ⟨k,p⟩ : ∃ k, serves L k (put x j v) := by
        generalize put x j v = y at b ⊢
        cases s.connected _ b with
        | here => exact ⟨i,s.direction⟩
        | step _ t w => exact ⟨_,keep t w⟩
      have e := same_rank s (j:=k) ⟨_,b,p⟩
      have q : serves L j (put x j v) :=
        ⟨⟨by rw [field_self]; exact l.2.1,fun t f => by
          rw [same_rank s u,←e]; exact p.1.2 t f⟩,axis x j,by rw [put_twice,put_back,l.1]⟩
      have h := s.closed _ _ q (axis x j)
      rw [put_twice,put_back] at h
      exact h.symm
    exact s.closed _ _ (lone_serves s u m l).1 v
  have eq (x) : K x * (loneAt L i j x * allAt j P x) =
      loneAt L i j x * allAt j g x := by
    by_cases e : Lone L i j x
    · simp only [g,allAt,sum4,sum3,fixed x e,Nat.mul_add]
      ac_rfl
    simp [loneAt,e]
  unfold subtotal
  rw [funext eq,line_swap]
  simp only [g,Nat.mul_assoc]

/-- The unpaid part minus the off-line surplus and overpayments is
exactly 108 times the island's deficit. No disjointness across axes. -/
theorem exact_account (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (u : Used L K j) :
    108 * census 1 1 K + subtotal K (extra L K i j) =
      108 * subtotal K (count L) + subtotal K (short L K i j) := by
  let P := price L (omitOne L K j)
  let D x := loneAt L i j x * allAt j P x
  let E x := P x * allAt j (loneAt L i j) x
  have e (x) : extra L K i j x + E x + 108 * loneAt L i j x =
      P x + D x + short L K i j x := by
    have z := unit cov i j x
    have a : (1 - allAt j (loneAt L i j) x)*P x + E x = P x := by
      unfold E
      rcases (show allAt j (loneAt L i j) x = 0 ∨ allAt j (loneAt L i j) x = 1 by omega)
        with h|h <;> simp [h]
    have b : loneAt L i j x * (incomeAt L K j x - 108) + 108 * loneAt L i j x =
        D x + short L K i j x := by
      unfold D short incomeAt
      by_cases l : Lone L i j x <;> simp [loneAt,l,P] <;> omega
    unfold extra
    unfold P at *
    omega
  have plus (f g : Window d → Nat) :
      subtotal K (fun c => f c + g c) = subtotal K f + subtotal K g := by
    simp only [subtotal,Nat.mul_add,census_add]
  have t := congrArg (subtotal K) (funext e)
  rw [plus,plus,plus,plus] at t
  have sc : subtotal K (fun x => 108 * loneAt L i j x) = 108 * subtotal K (loneAt L i j) := by
    simp only [subtotal,Nat.mul_left_comm _ 108,census_mul]
  have v : subtotal K D = subtotal K E := assign s u P
  have c := island_account cov s w u
  unfold P at t
  omega

theorem quantitative (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (u : Used L K j) :
    108 * census 1 1 K + subtotal K (extra L K i j) + subtotal K (penalty L K i j) ≤
      108 * subtotal K (count L) + 96 * subtotal K (deepAt L K i j) := by
  have row (x) : K x * short L K i j x + K x * penalty L K i j x ≤
      96 * (K x * deepAt L K i j x) := by
    by_cases m : K x = 0
    · simp [m]
    rw [←Nat.mul_add,Nat.mul_left_comm 96]
    apply Nat.mul_le_mul_left
    by_cases b : Deep L K i j x
    · have e := per_line cov s w u m b
      simp only [penalty,deepAt,ite_eq_left b,Nat.one_mul,Nat.mul_one]
      split <;> omega
    simp only [penalty,deepAt,ite_eq_right b,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    by_cases l : Lone L i j x
    · have h : 108 ≤ incomeAt L K j x := Nat.le_of_not_lt fun t => b ⟨l,t⟩
      simp [short,Nat.sub_eq_zero_of_le h]
    simp [short,loneAt,l]
  have g := census_mono 1 1 row
  rw [census_add,census_mul] at g
  have t := exact_account cov s w u
  unfold subtotal at *
  omega

theorem simultaneous (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (loss : subtotal K (count L) < census 1 1 K) :
    width L K = 5 ∧ ∀ j, Used L K j →
      census 1 1 K - subtotal K (count L) < subtotal K (deepAt L K i j) ∧
      ∃ x, K x ≠ 0 ∧ Deep L K i j x := by
  refine ⟨Nat.le_antisymm w (at_least_five cov s loss),fun j u => ?_⟩
  have h := quantitative cov s w u
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction; intro no
  have eq (x) : K x * deepAt L K i j x = 0 := by
    by_cases m : K x = 0
    · simp [m]
    have b : ¬Deep L K i j x := fun t => no ⟨x,m,t⟩
    simp [deepAt,b]
  have z : subtotal K (deepAt L K i j) = 0 := by
    unfold subtotal; rw [funext eq,census_const,Nat.zero_mul]
  omega

/-- Effective width rather than SCC size. It suffices to pay any one
direction of each width-five island. -/
theorem settle (cov : Double L)
    (cap : ∀ K a i, Island L K a i → width L K ≤ 5)
    (paid : ∀ K a i, Island L K a i → width L K = 5 →
      ∃ j, Used L K j ∧ subtotal K (short L K i j) ≤ subtotal K (extra L K i j)) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨K,a,i,s,n⟩ := isolate cov small
  change subtotal K (count L) < census 1 1 K at n
  have w := cap K a i s
  obtain ⟨j,u,p⟩ := paid K a i s (simultaneous cov s w n).1
  have := exact_account cov s w u
  omega

end Ternary.Active.Refine.Cascade.Crossing
