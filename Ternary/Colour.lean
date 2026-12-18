import Ternary.ColourBasic

/-!
# Fourteen orbits of ternary colourings of S₃

Order the six positions as in `perms`, then compare words as base-three
integers. The kernel checks that every nonlisted word admits a strictly
smaller equivalent word and that no listed word does.
-/
namespace Ternary.Label
open S3

private def word (a b c d e f : Fin 3) : Colour
  | abc => a
  | acb => b
  | bac => c
  | bca => d
  | cab => e
  | cba => f

/-- Lexicographically least representatives, in permutation order. -/
def rep (i : Fin 14) : Colour :=
  match i.val with
  | 0  => word 0 0 0 0 0 0
  | 1  => word 0 0 0 0 0 1
  | 2  => word 0 0 0 0 1 1
  | 3  => word 0 0 0 0 1 2
  | 4  => word 0 0 0 1 1 0
  | 5  => word 0 0 0 1 1 1
  | 6  => word 0 0 0 1 1 2
  | 7  => word 0 0 0 1 2 0
  | 8  => word 0 0 0 1 2 1
  | 9  => word 0 0 1 1 2 2
  | 10 => word 0 0 1 2 1 2
  | 11 => word 0 0 1 2 2 1
  | 12 => word 0 1 1 0 0 1
  | _  => word 0 1 1 0 0 2

private def code (a : Colour) : Nat :=
  (a abc).val*243 + (a acb).val*81 + (a bac).val*27 +
  (a bca).val*9 + (a cab).val*3 + (a cba).val

private theorem code_inj {a b : Colour} (h : code a = code b) : a = b := by
  unfold code at h
  funext s
  cases s <;> omega

private def twist (a : Colour) (u v w : S3) : Colour :=
  fun s => act w (a (comp (comp u s) v))

private theorem twist_rel (a : Colour) (u v w : S3) :
    Related (twist a u v w) a :=
  ⟨u,v,inv w,fun _ => (inv_act w _).symm⟩

private def step (a : Colour) : Bool :=
  (perms.any fun u => perms.any fun v => perms.any fun w =>
    decide (code (twist a u v w) < code a)) ||
  (List.finRange 14).any fun i => decide (code (rep i) = code a)

set_option maxHeartbeats 4000000 in
private theorem descent (a : Colour) : step a = true := by
  have finite : ∀ b c d e f g : Fin 3, step (word b c d e f g) = true := by
    decide +kernel
  have e : a = word (a abc) (a acb) (a bac) (a bca) (a cab) (a cba) := by
    funext s; cases s <;> rfl
  rw [e]; exact finite _ _ _ _ _ _

/-- Every colouring is equivalent to a listed representative. -/
theorem exhaustive (a : Colour) : ∃ i, Related a (rep i) := by
  induction hn : code a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    have h := descent a
    simp only [step, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨u,_,v,_,w,_,hlt⟩ | ⟨i,_,he⟩
    · obtain ⟨i,hi⟩ := ih _ (hn ▸ hlt) (twist a u v w) rfl
      exact ⟨i,(twist_rel a u v w).symm.trans hi⟩
    · rw [← code_inj he]; exact ⟨i,Related.refl _⟩

set_option maxHeartbeats 4000000 in
private theorem minimal (i : Fin 14) (u v w : S3) :
    code (rep i) ≤ code (twist (rep i) u v w) := by
  have test : ∀ j : Fin 14, (perms.all fun x => perms.all fun y => perms.all fun z =>
      decide (code (rep j) ≤ code (twist (rep j) x y z))) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at test
  exact test i u (mem_perms u) v (mem_perms v) w (mem_perms w)

private theorem rel_le {i j : Fin 14} (h : Related (rep i) (rep j)) :
    code (rep j) ≤ code (rep i) := by
  obtain ⟨u,v,w,h⟩ := h
  have he : twist (rep j) u v (inv w) = rep i := by
    funext s; unfold twist; rw [h, inv_act]
  exact he ▸ minimal j u v (inv w)

/-- The fourteen representatives are pairwise inequivalent. -/
theorem separate {i j : Fin 14} (h : Related (rep i) (rep j)) : i = j := by
  have uniq : ∀ k l : Fin 14, code (rep k) = code (rep l) → k = l := by decide +kernel
  exact uniq i j (Nat.le_antisymm (rel_le h.symm) (rel_le h))

end Ternary.Label
