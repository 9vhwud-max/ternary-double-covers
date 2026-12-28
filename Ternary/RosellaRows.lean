import Ternary.RosellaTrap

/-! Joint tricolour or pure variations affect two rows simultaneously. -/
namespace Ternary.Rosella
open Lower Chart
set_option maxHeartbeats 2750000
set_option maxRecDepth 4096

open Greylag
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
theorem escape (g : Varies B j) (s : Side) : ∃ b, B b ∧ b j≠s := by
  obtain ⟨x,hx,y,hy,h⟩ := g
  by_cases v : x j=s
  · exact ⟨y,hy,fun e => h (v.trans e.symm)⟩
  exact ⟨x,hx,v⟩

theorem pure_diffs (h : Three B i) (a : ¬Pin B i) (g : Varies B j) :
    2≤diffsum B i j := by
  by_cases d : diffsum B i j≤1
  · obtain ⟨v,s,hs⟩ := trapped h d
    obtain ⟨b,hb,e⟩ := escape g s
    exact False.elim (a ⟨b,hb,v,hs b hb e⟩)
  omega

theorem letter_star (f : Cut → Nat) (v : Fin 3) :
    f (some v)+f none≤Greylag.four f := by
  unfold Greylag.four
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem mixed_diffs (h : Three B i) (g : Varies B j) : 1≤diffsum B i j := by
  by_cases d : diffsum B i j≤0
  · obtain ⟨v,s,hs⟩ := trapped h (by omega : diffsum B i j≤1)
    obtain ⟨b,hb,e⟩ := escape g s
    obtain ⟨a,ha⟩ := (by decide : ∀ x : Fin 3, ∃ y, x≠y) v
    obtain ⟨x,hx,t⟩ := h a
    have tx : x j=s := by
      apply Classical.byContradiction;intro ne
      have := hs x hx ne
      rw [t] at this;cases this
    have hz : flag B i j (some v)=1 := yes
      ⟨b,⟨hb,by rw [hs b hb e];exact one_mark _⟩,
        x,⟨hx,by rw [t];exact (pair_mark _ _).mpr ha⟩,by rw [tx];exact e⟩
    have t := letter_star (flag B i j) v
    unfold diffsum at d;omega
  omega

theorem tri_diffs (h : Three B i) (g : Three B j) : 2≤diffsum B i j := by
  by_cases d : diffsum B i j≤1
  · obtain ⟨v,s,hs⟩ := trapped h d
    have l : ∃ a b : Fin 3, Side.omitOne a≠s ∧ Side.omitOne b≠s ∧ a≠b := by
      clear hs
      cases s <;> rename_i w <;> revert w <;> decide
    obtain ⟨a,b,ea,eb,ne⟩ := l
    obtain ⟨x,hx,tx⟩ := g a
    obtain ⟨y,hy,ty⟩ := g b
    have nx := hs x hx (by rw [tx];exact ea)
    have ny := hs y hy (by rw [ty];exact eb)
    have r (u : Cut) (z : shows u (.one v)=1) : flag B i j u=1 := yes
      ⟨x,⟨hx,by rw [nx];exact z⟩,y,⟨hy,by rw [ny];exact z⟩,
        by rw [tx,ty];simp [ne]⟩
    have t := letter_star (flag B i j) v
    rw [r _ (one_mark _),r _ ((star _).mpr ⟨_,rfl⟩)] at t
    unfold diffsum at d;omega
  omega

end Ternary.Rosella
