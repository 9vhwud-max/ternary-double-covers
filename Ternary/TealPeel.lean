import Ternary.SanderlingRadius

namespace Ternary.Teal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Loon Parula
variable {d K C H p q : Nat} {L X E : List (Box d)} {U V Z Y : Weight d}

/-! An additive shadow certificate for the removal of a sublist. -/

section
/-- Every sublist must have a large one-step upper shadow.
The majorant z may be any natural-number-valued function. -/
def Expands (K : Nat) (L : List (Box d)) : Prop :=
  ∀ E : List (Box d), E.Sublist L → ∀ z, Shadow (touch E) z →
    d*2^d*E.length ≤ K*census 1 1 z

theorem split_off (hs : E.Sublist L) :
    ∃ X : List (Box d), X.Sublist L ∧ X.length+E.length=L.length ∧
      CoversAway L X (touch E) := by
  suffices ∃ X : List (Box d), X.Sublist L ∧ X.length+E.length=L.length ∧
      ∀ v, units E v=[] → units L v=units X v by
    obtain ⟨X,hx,hl,hu⟩ := this
    refine ⟨X,hx,hl,fun v hv => hu v (List.length_eq_zero_iff.mp ?_)⟩
    change countAt E v = 0
    unfold touch at hv
    split at hv <;> omega
  induction hs with
  | slnil => exact ⟨[],.slnil,rfl,fun _ _ => rfl⟩
  | cons b _ ih =>
    obtain ⟨X,hx,hl,hu⟩ := ih
    refine ⟨b::X,.cons_cons b hx,by simp only [List.length_cons]; omega,?_⟩
    intro v hv
    have h := hu v hv
    unfold units at *
    simp only [List.filter_cons,h]
  | cons_cons b _ ih =>
    obtain ⟨X,hx,hl,hu⟩ := ih
    refine ⟨X,.cons b hx,by simp only [List.length_cons]; omega,?_⟩
    intro v hv
    unfold units at *
    simp only [List.filter_cons] at hv ⊢
    split at hv
    · contradiction
    · next hn =>
      rw [ite_eq_right hn]
      exact hu v hv

theorem join_shadows (s : Shadow U Z) (t : Shadow V Y) :
    Shadow (fun v => U v+V v) (fun v => Z v+Y v) := by
  refine ⟨fun v => Nat.add_le_add (s.keep v) (t.keep v),?_⟩
  intro v hv i
  by_cases h : 0<U v
  · have := s.up v h i; omega
  · have := t.up v (by omega) i; omega

theorem join_erasures (g : CoversAway L X U) (f : CoversAway X E V) :
    CoversAway L E (fun v => U v+V v) := by
  intro v hv
  change U v + V v = 0 at hv
  exact (g v (by omega)).trans (f v (by omega))
end

/-! A single sublist with expansion on every group. -/

section
/-- Repeated removal of cheap groups, with a single charge for each
removal. This step uses no cover conditions. -/
theorem peel (K : Nat) (L : List (Box d)) :
    ∃ (X : List (Box d)) (u z : Weight d),
      X.Sublist L ∧ Expands K X ∧ CoversAway L X u ∧ Shadow u z ∧
      K*census 1 1 z+d*2^d*X.length ≤ d*2^d*L.length := by
  generalize he : L.length = n
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases h : Expands K L
    · refine ⟨L,fun _ => 0,fun _ => 0,.refl _,h,fun _ _ => rfl,
        ⟨fun _ => Nat.le_refl _,fun _ hv => (Nat.lt_irrefl _ hv).elim⟩,?_⟩
      simp [census_const,he]
    unfold Expands at h
    obtain ⟨E,he'⟩ := Classical.not_forall.mp h
    obtain ⟨hs,hf⟩ := Classical.not_imp.mp he'
    obtain ⟨z,hz⟩ := Classical.not_forall.mp hf
    obtain ⟨ht,hc⟩ := Classical.not_imp.mp hz
    obtain ⟨R,hr,hl,hg⟩ := split_off hs
    have hp : 0<E.length := by
      apply Nat.lt_of_not_ge
      intro hh
      rw [show E.length=0 by omega,Nat.mul_zero] at hc
      omega
    obtain ⟨X,u,y,hx,hh,gu,sy,hb⟩ := ih R.length (by omega) (L:=R) rfl
    refine ⟨X,fun v => touch E v+u v,fun v => z v+y v,hx.trans hr,hh,
      join_erasures hg gu,join_shadows ht sy,?_⟩
    rw [census_add,Nat.mul_add]
    have hsum := congrArg (fun t => d*2^d*t) (hl.trans he)
    simp only [Nat.mul_add] at hsum
    omega
end

end Ternary.Teal
