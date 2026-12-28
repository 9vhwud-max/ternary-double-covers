import Ternary.OilbirdActual

/-! Equality for a cover not certified by the three given heads in any fixed order. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem heads : (∀ b∈cross4, Matches (Goldcrest.free 4) b) ∧
    (∀ b∈west4, Matches (pattern true true false false) b) ∧
    (∀ b∈east4, Matches (pattern false false true true) b) := by
  refine ⟨?_,?_,?_⟩ <;> intro b h
  · rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    cases h
  · rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    cases h
  · rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    cases h

theorem fitting : ∀ C∈islands4, (∀ b∈C, Matches (Goldcrest.free 4) b) ∨
    (∀ b∈C, Matches (pattern true true false false) b) ∨
    (∀ b∈C, Matches (pattern false false true true) b) := by
  intro C h
  simp only [islands4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inl heads.1
  · exact .inr (.inl heads.2.1)
  exact .inr (.inr heads.2.2)

theorem sharp : 2^4+groups islands4 ≤ islands4.flatten.length+tiles4.length ∧
    islands4.flatten.length+tiles4.length=2^4+3 ∧ groups islands4=3 :=
  ⟨three_templates actual (fun _ h => even (components _ h)) fitting,by decide +kernel⟩

theorem separate_islands : Apart cross4 (west4++east4) ∧ Apart west4 east4 ∧
    ∀ C∈islands4, AllMeet C := by
  have h : DawnMix.Mixed (cross4++(west4++east4)) tiles4 := by simpa [islands4] using actual
  have g : DawnMix.Mixed (west4++(cross4++east4)) tiles4 := by
    intro x
    have q := h x
    simp only [joined] at q ⊢
    omega
  have w := separated g (components _ (by simp [islands4]))
  refine ⟨separated h (components _ (by simp [islands4])),
    fun _ a _ b => w _ a _ (List.mem_append_right _ b),?_⟩
  intro C hc b hb c h'
  rcases fitting _ hc with m|m|m <;> exact meet_template (m _ hb) (m _ h')

end Ternary.Oilbird
