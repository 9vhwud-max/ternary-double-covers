import Ternary.Cycle
import Ternary.Wall

/-! The bound on nonempty skeletons is sharp, and the cyclic patch family is minimal. -/

namespace Ternary
open Wall Cycle

/-- The threshold question of White, Remark 8.3, in the occurrence model.
    No distinctness hypothesis is necessary, so this also covers sets of words. -/
def MeetsThreshold : Prop :=
  ∃ (j : Nat) (S C : List (Box j)), S ≠ [] ∧ (∀ b ∈ S, AllPair b) ∧
    (∀ x : Point j, tally S x + 2 * tally C x = 2) ∧ S.length + C.length = 2^j

theorem no_threshold : ¬ MeetsThreshold := by
  rintro ⟨_, S, C, hp, hs, hc, he⟩
  have := barrier S C hp hs hc
  omega

private theorem pairs_front {j : Nat} (v : Fin 3) {L : List (Box j)}
    (h : ∀ b ∈ L, AllPair b) : ∀ b ∈ front (.omitOne v) L, AllPair b := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact h a ha

private theorem pairs_solid (u : Bool) (j : Nat) :
    ∀ b ∈ solid (stay u) j, AllPair b := by
  induction j with
  | zero => intro _ _; exact True.intro
  | succ n ih => rw [solid]; exact pairs_front _ ih

private theorem pairs_single (u : Bool) (j : Nat) :
    ∀ b ∈ single true u j, AllPair b := by
  induction j with
  | zero => simp [single]
  | succ n ih =>
    intro b hb
    rw [single] at hb
    rcases List.mem_append.mp hb with h|h
    · exact pairs_front (digit (!u)) ih b h
    · exact pairs_front 2 (pairs_solid (!u) n) b h

theorem cycle_all_pair (j : Nat) : ∀ b ∈ wide j, AllPair b := by
  intro b hb
  rcases List.mem_append.mp hb with h|h
  · exact pairs_single false j b h
  · exact pairs_single true j b h

theorem sharp (j : Nat) (hj : 0 < j) :
    wide j ≠ [] ∧ (∀ b ∈ wide j, AllPair b) ∧
    (∀ x : Point j, tally (wide j) x + 2 * tally (masks j) x = 2) ∧
    (wide j).length + (masks j).length = 2^j+1 := by
  have h := len_wide j
  have h' := len_masks j hj
  refine ⟨?_, cycle_all_pair j, certificate, by omega⟩
  intro e; rw [e, List.length_nil] at h; omega

theorem optimal_masks {j : Nat} (hj : 0 < j) (C : List (Box j))
    (h : ∀ x : Point j, tally (wide j) x + 2 * tally C x = 2) :
    (masks j).length ≤ C.length := by
  obtain ⟨hn, ha, _, he⟩ := sharp j hj
  have := barrier (wide j) C hn ha h
  omega

end Ternary
