import Ternary.GannetBudget

/-! Strictness for ordinary covers; necessary interference in every short cover. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


theorem ordinary_safe {B : List (Box d)} (h : Double B)
    (hp : Protected (tag B []) r) :
    2^d < B.length := by
  have hm : DawnMix.Mixed B [] := by
    intro x
    rw [h x]
    rfl
  have ht := mixed_safe hm hp
  rw [List.length_nil,Nat.add_zero] at ht
  by_cases he : big (tag B []) r=0
  · apply Root.root_strict h r
    intro b hb
    have hh : (b,false) ∈ tag B [] := by simp [tag,hb]
    have hh' := member_le hh (high r)
    change high r (b,false) ≤ big (tag B []) r at hh'
    rw [he,high] at hh'
    simp only at hh'
    split at hh' <;> omega
  omega

/-- An unshielded negative has a different negative neighbour (possibly
at the same vertex) lacking one of its free directions. -/
theorem conflicts {m : Word Bool d} (hn : ¬ Shield L r m a) :
    ∃ i, Free r a.1 i ∧ ∃ u∈L, u≠a ∧ ¬Free r u.1 i ∧
      (bid r m u<0 ∨ bid r (other m i) u<0) := by
  apply Classical.byContradiction
  intro he
  apply hn
  intro i hi u hu ht
  by_cases e : Free r u.1 i
  · exact e
  exact False.elim (he ⟨i,hi,u,hu,fun h => e (h.symm ▸ hi),e,ht⟩)

/-- Every root of a short mixed cover forces a simultaneous local conflict. -/
theorem obstruction (h : Covers L) (hs : L.length < 2^d) (r : Point d) :
    ∃ m, (∃ a∈L, bid r m a<0) ∧ ∀ a∈L, bid r m a<0 →
      ∃ i, Free r a.1 i ∧ ∃ u∈L, u≠a ∧ ¬Free r u.1 i ∧
        (bid r m u<0 ∨ bid r (other m i) u<0) := by
  apply Classical.byContradiction
  intro he
  have hp : Protected L r := by
    intro m hm
    apply Classical.byContradiction
    intro hn
    apply he
    refine ⟨m,hm,?_⟩
    intro a ha hb
    exact conflicts fun hc => hn ⟨a,ha,hb,hc⟩
  have := protection h hp
  omega

end Ternary.Gannet
