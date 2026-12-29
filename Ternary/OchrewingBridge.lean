import Ternary.HatchetwingHard

/-! Choose a letter retaining every side on another axis. -/
namespace Ternary.Ochrewing
open Lower Chart
set_option maxHeartbeats 3410000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : Pool I} {i j k : I}
/-- Restriction at i still realizes every side previously found at j. -/
def All (B : Pool I) (i j : I) (u : Cut) :=
  ∀ b, B b → ∃ c, Branch B i u c ∧ c j=b j

theorem letter_bridge (a : Three B i) (v : Fin 3)
    (z : Rosella.flag B i j (some v)=0) (u : Fin 3)
    (b : I → Side) (h : Branch B i (some v) b) :
    ∃ c, Branch B i (some u) c ∧ c j=b j := by
  obtain ⟨t,p,q⟩ := (by decide : ∀ v u : Fin 3, ∃ t, v≠t ∧ u≠t) v u
  obtain ⟨c,hc,w⟩ := a t
  refine ⟨c,⟨hc,by rw [w];exact (pair_mark _ _).mpr q⟩,?_⟩
  exact nonvary z ⟨hc,by rw [w];exact (pair_mark _ _).mpr p⟩ h

theorem two_letters (a : Three B i) (u : Fin 3)
    (z : ∀ v, v≠u → Rosella.flag B i j (some v)=0) :
    All B i j (some u) := by
  intro b h
  obtain ⟨v,hv⟩ := (show ∀ s : Side, ∃ v, shows (some v) s=1 from by
    intro s;cases s <;> rename_i t <;> revert t <;> decide) (b i)
  by_cases e : v=u
  · subst v;exact ⟨b,⟨h,hv⟩,rfl⟩
  exact letter_bridge a _ (z _ e) u _ ⟨h,hv⟩

theorem star_letter (a : Three B i) (p : Pin B i) (v : Fin 3)
    (z : Rosella.flag B i j (some v)=0) (w : Rosella.flag B i j none=0) :
    ∃ u : Fin 3, All B i j (some u) := by
  obtain ⟨x,hx,t,s⟩ := p
  obtain ⟨u,e,k⟩ := (by decide : ∀ v t : Fin 3, ∃ u, u≠v ∧ (t=u ∨ t=v)) v t
  refine ⟨u,?_⟩
  intro b h
  by_cases r : shows (some u) (b i)=1
  · exact ⟨b,⟨h,r⟩,rfl⟩
  by_cases y : shows (some v) (b i)=1
  · exact letter_bridge a _ z _ _ ⟨h,y⟩
  have m : shows none (b i)=1 := by
    have f : ∀ t : Side, ∀ u v : Fin 3, u≠v → shows (some u) t≠1 →
        shows (some v) t≠1 → shows none t=1 := by
      intro q;cases q <;> rename_i t <;> revert t <;> decide
    exact f _ _ _ e r y
  have l := nonvary w ⟨hx,(star _).mpr ⟨_,s⟩⟩ ⟨h,m⟩
  rcases k with rfl|rfl
  · exact ⟨x,⟨hx,by rw [s];exact one_mark _⟩,l⟩
  obtain ⟨c,g,q⟩ := letter_bridge a _ z u x ⟨hx,by rw [s];exact one_mark _⟩
  exact ⟨c,g,q.trans l⟩

end Ternary.Ochrewing
