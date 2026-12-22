import Ternary.JadeDistDefs
import Ternary.JadeStrict

namespace Ternary.Jade
open DawnMix JadeDist

private theorem minimize {α : Type} (P : α → Prop) (f : α → Nat)
    (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ n, (∃ a, P a ∧ f a = n) → ∃ a, P a ∧ ∀ b, P b → f a ≤ f b from
    this _ ⟨x,hx,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨a,ha,ea⟩
    by_cases low : ∃ b, P b ∧ f b < n
    · obtain ⟨b,hb,lt⟩ := low
      exact ih _ lt ⟨b,hb,rfl⟩
    exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun l => low ⟨b,hb,by omega⟩)⟩

theorem tighten {D : Nat} {S V : List (Box D)} (h : Mixed S V) :
    ∃ A M : List (Box D), Tight A M ∧ A.length + M.length ≤ S.length + V.length := by
  let C := List (Box D) × List (Box D)
  obtain ⟨⟨X,Y⟩,h₁,h₂⟩ := minimize (fun c : C => Mixed c.1 c.2)
    (fun c => c.1.length + c.2.length) ⟨(S,V),h⟩
  obtain ⟨⟨A,M⟩,⟨m,e⟩,l⟩ := minimize
    (fun c : C => Mixed c.1 c.2 ∧ c.1.length + c.2.length = X.length + Y.length)
    (fun c => c.2.length) ⟨(X,Y),h₁,rfl⟩
  change A.length + M.length = X.length + Y.length at e
  have t (B K : List (Box D)) (z : Mixed B K) : A.length + M.length ≤ B.length + K.length :=
    e ▸ h₂ (B,K) z
  exact ⟨A,M,⟨⟨m,t⟩,fun B K z eq => l (B,K) ⟨z,eq.trans e⟩⟩,t _ _ h⟩

/-- A simultaneous witness: first in dimension, then least in price, then
least in mask count. No compatibility between independent minimizers is assumed. -/
theorem first (bad : ¬ ∀ D, Ordinary D) :
    ∃ d, 0 < d ∧ (∀ r, r < d+3 → Floor r) ∧
    ∃ A M : List (Box (d+3)), Tight A M ∧ A.length + M.length < 8*2^d := by
  have z : ∃ r, ¬ Floor r := Classical.byContradiction fun no =>
    bad (equivalence.mpr fun r => Classical.byContradiction fun nr => no ⟨r,nr⟩)
  obtain ⟨D,h,lo⟩ := minimize (fun r => ¬ Floor r) id z
  have u : ∃ S V : List (Box D), Mixed S V ∧ S.length + V.length < 2^D := by
    apply Classical.byContradiction; intro no
    exact h (fun S V p => Nat.le_of_not_gt fun lt => no ⟨S,V,p,lt⟩)
  obtain ⟨S,V,p,lt⟩ := u
  have a : 4 ≤ D := by
    have := EmberLift.sizeSeven p lt
    have b : D ≠ 3 := fun e => h (e.symm ▸ floorThree)
    have : 2 < D := by
      apply Classical.byContradiction;intro no
      have c := Nat.pow_le_pow_right (n:=2) (by decide) (show D ≤ 2 by omega)
      omega
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ D by omega)
  obtain ⟨A,M,t,e⟩ := tighten p
  refine ⟨d,by omega,fun r l => Classical.byContradiction fun c =>
    Nat.not_le_of_gt l (lo r c),A,M,t,?_⟩
  rw [Nat.pow_add,Nat.mul_comm] at lt
  omega

end Ternary.Jade
