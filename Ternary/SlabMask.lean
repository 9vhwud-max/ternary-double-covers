import Ternary.JointMask

/-! On a four-axis slab inside a terminal group of five, the fifth
axis may be treated as exterior when each of its lines witnesses
an actual change of exterior activity. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {K : Window d → Nat}

theorem slab_cost (cov : Double L) (five : size A = 5)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) {i : Fin d} (a : ¬A i)
    (sub : ∀ x, K x ≤ Y L A x)
    (fixed : ∀ j, ¬A j → j ≠ i → ∀ x u, K (put x j u) = K x)
    (split : ∀ x, K x ≠ 0 → ∃ u, Y L A (put x i u) = 0) :
    21 * census 1 1 K ≤ 16 * subtotal K (count L) := by
  classical
  let B := fun j => A j ∨ j = i
  have calc_size (B : Fin d → Prop) (b : ∀j, B j ↔ A j ∨ j=i) : size B = 4 := by
    have e (j) : (if ¬A j then 1 else 0) =
        (if ¬B j then 1 else 0) + (if j=i then 1 else 0) := by
      by_cases q : j=i
      · subst j; simp [b,a]
      simp [b,q]
    have h := congrArg sumI (funext e)
    rw [sumI_add,sumI_delta] at h
    change size A = size B + 1 at h
    omega
  have four := calc_size B (fun _ => Iff.rfl)
  apply whole_cost cov (fun _ => Modular.four) four
  · intro x
    by_cases z : K x = 0
    · simp [z]
    have y : Y L A x = 1 := by
      have := sub x
      have := outside_odd (L:=L) (A:=A) x
      omega
    have clean : Y L B x = 1 := by
      apply Y_eq.mpr
      rintro ⟨j,b,o⟩
      rcases b with b|rfl
      · exact Y_eq.mp y ⟨j,b,o⟩
      obtain ⟨u,h⟩ := split x z
      have t : Y L A (put x j u) = 1 := by
        apply Y_eq.mpr
        rintro ⟨k,c,p⟩
        exact sink j k a c ⟨x,u,o,fun q => Y_eq.mp y ⟨k,c,q.symm.trans p⟩⟩
      omega
    rw [clean,←y]
    exact sub x
  intro j b
  exact fixed j (fun h => b (.inl h)) (fun h => b (.inr h))

end Ternary.Active.Refine.Cascade
