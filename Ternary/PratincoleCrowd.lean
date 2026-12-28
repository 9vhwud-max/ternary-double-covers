import Ternary.PratincoleSplit

/-! The only two possible obstructions at a static layer. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def Crowd (V : List (List (Box (j+1)))) :=
  (∃ C∈V, 3≤bill (Triple C)) ∨
  ∃ C∈V, ∃ D∈V, C≠D ∧ 2≤bill (Triple C) ∧ 2≤bill (Triple D)

theorem without_crowd (h : ¬Crowd V) : ∃ U, bill U≤1 ∧ Desk V U := by
  by_cases hs : ∃ C∈V, 2≤bill (Triple C)
  · obtain ⟨C,hc,ht⟩ := hs
    have ha : bill (Triple C)≤1+1 := by
      have hb : ¬3≤bill (Triple C) := fun e => h (.inl ⟨C,hc,e⟩)
      omega
    obtain ⟨U,Y,hu,hy,hc'⟩ := split_price ha
    refine ⟨U,hu,?_⟩
    intro D hd
    by_cases he : C=D
    · subst D;exact ⟨Y,hy,hc'⟩
    have hl : ¬2≤bill (Triple D) := fun e => h (.inr ⟨C,hc,D,hd,he,ht,e⟩)
    exact ⟨Triple D,by omega,fun _ e => .inr e⟩
  refine ⟨fun _ => False,by rw [no_charge];omega,?_⟩
  intro C hc
  have hl : ¬2≤bill (Triple C) := fun e => hs ⟨C,hc,e⟩
  exact ⟨Triple C,by omega,fun _ e => .inr e⟩

end Ternary.Pratincole
