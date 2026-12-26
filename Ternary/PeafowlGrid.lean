import Ternary.PeafowlNormal

/-! Occurrence-level trifference and simplicity from the light cap. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

noncomputable def sectionAt (L : List (Tile α)) (x : Tile α) :=
  L.filter fun w => decide (Meets w x)

def Light (L : List (Tile α)) : Prop := ∀ x, (sectionAt L x).length ≤ 2

def EvenGrid (L : List (Tile α)) : Prop := ∀ x, (sectionAt L x).length % 2 = 0

variable {L : List (Tile α)} {x : Tile α}

@[simp]
theorem mem_section : w ∈ sectionAt L x ↔ w ∈ L ∧ Meets w x := by
  simp [sectionAt]

theorem spare (i j : Option Bool) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_cases g : i ≠ none ∧ j ≠ none
  · exact ⟨none,g⟩
  by_cases h : i ≠ some false ∧ j ≠ some false
  · exact ⟨some false,h⟩
  exact ⟨some true, by grind⟩

theorem Together.common (h : Together u v w) :
    ∃ x, Meets u x ∧ Meets v x ∧ Meets w x := by
  have g (i : α) : ∃ k, u i ≠ k ∧ v i ≠ k ∧ w i ≠ k := by
    rcases h i with e|e|e
    · obtain ⟨k,hk,hw⟩ := spare (v i) (w i)
      exact ⟨k,by rw [e]; exact hk,hk,hw⟩
    · obtain ⟨k,hk,hw⟩ := spare (v i) (w i)
      exact ⟨k,by rw [e]; exact hw,hk,hw⟩
    · obtain ⟨k,hk,hw⟩ := spare (u i) (w i)
      exact ⟨k,hk,by rw [e]; exact hw,hw⟩
  exact ⟨fun i => Classical.choose (g i), fun i => (Classical.choose_spec (g i)).1,
    fun i => (Classical.choose_spec (g i)).2.1, fun i => (Classical.choose_spec (g i)).2.2⟩

theorem pair_list {β : Type} {x y : β} {A : List β} (le : A.length ≤ 2)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) : A = [x,y] ∨ A = [y,x] := by
  match A with
  | [] => simp at hx
  | [_] => simp at hx hy; exact False.elim (ne (hx.trans hy.symm))
  | [a,b] => simp at hx hy; grind
  | _::_::_::_ => simp at le

theorem Light.flat (p : Light L) (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (t : Together u v w) : Same u v w := by
  obtain ⟨x,a,b,c⟩ := t.common
  by_cases e : u = v
  · exact .inl e
  have h := pair_list (p x) (mem_section.mpr ⟨hu,a⟩) (mem_section.mpr ⟨hv,b⟩) e
  have m : w ∈ sectionAt L x := mem_section.mpr ⟨hw,c⟩
  right
  rcases h with h|h <;> simp [h] at m <;> grind

theorem filter_simple {β : Type} (A : List β)
    (h : ∀ w ∈ A, ∃ p : β → Bool, p w = true ∧ (A.filter p).Nodup) : A.Nodup := by
  induction A with
  | nil => simp
  | cons w A ih =>
    obtain ⟨p,pw,n⟩ := h w (by simp)
    simp [pw] at n
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ?_⟩
    · intro g
      exact n.1 g
    · intro v hv
      obtain ⟨q,qv,m⟩ := h v (List.mem_cons_of_mem _ hv)
      refine ⟨q,qv,?_⟩
      cases f : q w <;> simp [f] at m
      · exact m
      · exact m.2

theorem Light.simple [Nonempty α] (p : Light L) (ends : ∀ t, endpt t ∈ L) :
    L.Nodup := by
  apply filter_simple
  intro w hw
  obtain ⟨u,hu,ne⟩ : ∃ u ∈ L, u ≠ w := by
    by_cases g : endpt false = w
    · exact ⟨_, ends true, by rw [← g]; exact Ne.symm ends_differ⟩
    · exact ⟨_, ends false, g⟩
  have t : Together u w w := fun _ => .inr (.inr rfl)
  obtain ⟨x,a,b,_⟩ := t.common
  have h := pair_list (p x) (mem_section.mpr ⟨hu,a⟩) (mem_section.mpr ⟨hw,b⟩) ne
  refine ⟨fun y => decide (Meets y x), by simp [b], ?_⟩
  change (sectionAt L x).Nodup
  rcases h with h|h <;> simp [h,ne,Ne.symm ne]

end Ternary.Peafowl
