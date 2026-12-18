import Ternary.LabelDefs

/-! Elementary permutation identities and the action on six-letter words. -/
namespace Ternary.Label
open S3

theorem mem_perms (s : S3) : s ∈ perms := by cases s <;> decide

theorem comp_assoc (s t u : S3) : comp (comp s t) u = comp s (comp t u) := by
  cases s <;> cases t <;> cases u <;> rfl

theorem act_comp (s t : S3) (i : Fin 3) : act (comp s t) i = act s (act t i) := by
  revert i; cases s <;> cases t <;> decide +kernel

theorem inv_act (s : S3) (i : Fin 3) : act (inv s) (act s i) = i := by
  revert i; cases s <;> decide +kernel

theorem act_inv (s : S3) (i : Fin 3) : act s (act (inv s) i) = i := by
  revert i; cases s <;> decide +kernel

theorem inv_mul (s t : S3) : comp (inv s) (comp s t) = t := by
  cases s <;> cases t <;> rfl

theorem mul_inv (s t : S3) : comp (comp s t) (inv t) = s := by
  cases s <;> cases t <;> rfl

theorem inv_inv (s : S3) : inv (inv s) = s := by cases s <;> rfl

theorem Related.refl (a : Colour) : Related a a := by
  refine ⟨abc,abc,abc,fun s => ?_⟩
  have h : ∀ i, act abc i = i := by decide
  rw [h]; cases s <;> rfl

theorem Related.symm {a b : Colour} (h : Related a b) : Related b a := by
  obtain ⟨u,v,w,h⟩ := h
  refine ⟨inv u,inv v,inv w,fun s => ?_⟩
  have e := h (comp (comp (inv u) s) (inv v))
  have el : comp u (comp (inv u) s) = s := by simpa only [inv_inv] using inv_mul (inv u) s
  have er : comp (comp s (inv v)) v = s := by simpa only [inv_inv] using mul_inv s (inv v)
  rw [← comp_assoc u _ (inv v), el, er] at e
  rw [e, inv_act]

theorem Related.trans {a b c : Colour} (h : Related a b) (k : Related b c) : Related a c := by
  obtain ⟨u,v,w,h⟩ := h
  obtain ⟨u',v',w',k⟩ := k
  refine ⟨comp u' u,comp v v',comp w' w,fun s => ?_⟩
  rw [← comp_assoc _ v, comp_assoc u' u, comp_assoc u', k, h, act_comp]

end Ternary.Label
