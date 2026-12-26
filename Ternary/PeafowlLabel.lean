import Ternary.PeafowlGrid

/-! The occurrence theorem and the heavy-point obstruction. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

variable {L : List (Tile α)}

theorem other_word {β : Type} {A : List β} {u : β} (h : A.length ≤ 2)
    (e : A.length % 2 = 0) (d : A.Nodup) (m : u ∈ A) :
    ∃ v ∈ A, v ≠ u := by
  match A with
  | [] => simp at m
  | [_] => simp at e
  | [x,y] =>
    simp at d m
    rcases m with rfl|rfl
    · exact ⟨y,by simp,Ne.symm d⟩
    · exact ⟨x,by simp,d⟩
  | _::_::_::_ => simp at h

theorem Light.frame [Nonempty α] (p : Light L) (e : EvenGrid L)
    (ends : ∀ t, endpt t ∈ L) : Frame (fun w => w ∈ L) := by
  refine ⟨ends, fun h g b => p.flat h g b,?_⟩
  intro P
  have m : Meets (endpt true) (plane P) := by
    intro i
    by_cases g : P i <;> simp [endpt,plane,g]
  have n : (sectionAt L (plane P)).Nodup := (p.simple ends).filter _
  obtain ⟨v,hv,d⟩ := other_word (p _) (e _) n (mem_section.mpr ⟨ends true,m⟩)
  exact ⟨v, (mem_section.mp hv).1, d, (mem_section.mp hv).2⟩

theorem labelled [Nonempty α] (p : Light L) (e : EvenGrid L)
    (ends : ∀ t, endpt t ∈ L) (I : List α) (all : ∀ i, i ∈ I) :
    L.Nodup ∧ ∃ T, Rows (fun w => w ∈ L) T ∧
      (∀ U, Rows (fun w => w ∈ L) U → U = T) ∧
      (∀ a b c d e, ¬ Bow T a b c d e) ∧ ∀ w, w ∈ L ↔ Normal T w :=
  ⟨p.simple ends, joint (p.frame e ends) I all⟩

theorem forced_heavy [Nonempty α] (e : EvenGrid L) (ends : ∀ t, endpt t ∈ L)
    (row : ∀ i, ray T i ∈ L) (diag : ∀ i, T i i = false)
    (bad : Bow T a b c d k) : ∃ x, 4 ≤ (sectionAt L x).length := by
  by_cases h : ∃ x, 4 ≤ (sectionAt L x).length
  · exact h
  have hl : Light L := by
    intro x
    have hn : ¬ 4 ≤ (sectionAt L x).length := fun g => h ⟨x,g⟩
    have ee := e x
    omega
  have R : Rows (fun w => w ∈ L) T := ⟨hl.frame e ends,row,diag⟩
  exact False.elim (R.no_bow bad)

end Ternary.Peafowl
