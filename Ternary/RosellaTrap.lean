import Ternary.RosellaLedger

/-! One varying row forces all departures into the same singleton. -/
namespace Ternary.Rosella
open Lower Chart
set_option maxHeartbeats 2750000
set_option maxRecDepth 4096

open Greylag
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
theorem star (s : Side) : shows none s=1 ↔ ∃ a, s=.one a := by
  cases s <;> rename_i a <;> revert a <;> decide

theorem pair_mark (u v : Fin 3) : shows (some u) (.omitOne v)=1 ↔ u≠v := by
  revert u v;decide

theorem one_mark (a : Fin 3) : shows (some a) (.one a)=1 := by revert a;decide

theorem absent (h : ¬Pin B i) : ¬ Live (Branch B i none) := by
  rintro ⟨b,hb,he⟩
  exact h ⟨b,hb,(star _).mp he⟩

theorem present (h : Pin B i) : Live (Branch B i none) := by
  obtain ⟨b,hb,hc⟩ := h
  exact ⟨b,hb,(star _).mpr hc⟩

theorem tri_marks (h : Three B i) (u : Fin 3) : Live (Branch B i (some u)) := by
  obtain ⟨a,ha⟩ := (by decide : ∀ x : Fin 3, ∃ y, x≠y) u
  obtain ⟨b,hb,he⟩ := h a
  exact ⟨b,hb,by rw [he];exact (pair_mark _ _).mpr ha⟩

theorem tri_var (h : Three B i) : Varies B i := by
  obtain ⟨a,ha,t⟩ := h 0
  obtain ⟨b,hb,s⟩ := h 1
  exact ⟨a,ha,b,hb,by rw [t,s];decide⟩

theorem tri_span (h : Three B i) : span B i=3+unit (Pin B i) := by
  have w (u : Fin 3) : scan B i (some u)=1 := yes (tri_marks h _)
  have e : Live (Branch B i none) ↔ Pin B i := ⟨fun t => by
    apply Classical.byContradiction;intro m
    exact absent m t,present⟩
  unfold span Greylag.four
  rw [w,w,w]
  simp [scan,e]

noncomputable def flag (B : Pool I) (i j : I) (u : Cut) :=
  unit (Varies (Branch B i u) j)
noncomputable def diffsum (B : Pool I) (i j : I) := Greylag.four (flag B i j)

theorem no {P : Prop} (h : ¬P) : unit P=0 := ite_eq_right h

theorem nonvary {x y : I → Side} (h : flag B i j u=0)
    (a : Branch B i u x) (b : Branch B i u y) : x j=y j := by
  apply Classical.byContradiction;intro n
  have t : flag B i j u=1 := yes ⟨x,a,y,b,n⟩
  omega

theorem single_flag (r : Cut → Nat) (h : Greylag.four r≤1) :
    ∃ a : Fin 3, ∀ b, b≠a → r (some b)=0 := by
  unfold Greylag.four at h
  have f (b : Fin 3) : b=0 ∨ b=1 ∨ b=2 := by omega
  by_cases w : r (some 0)=0
  · by_cases v : r (some 1)=0
    · exact ⟨2,fun b m => by rcases f b with rfl|rfl|rfl <;> omega⟩
    exact ⟨1,fun b m => by rcases f b with rfl|rfl|rfl <;> omega⟩
  exact ⟨0,fun b m => by rcases f b with rfl|rfl|rfl <;> omega⟩

theorem trapped (h : Three B i) (d : diffsum B i j≤1) :
    ∃ (a : Fin 3) (s : Side), ∀ b, B b → b j≠s → b i=.one a := by
  obtain ⟨a,ha⟩ := single_flag _ d
  obtain ⟨x,hx,hc⟩ := h a
  refine ⟨a,x j,?_⟩
  intro b hb ne
  apply Classical.byContradiction;intro n
  have p : ∀ t : Side, ∀ z : Fin 3, t≠.one z → ∃ y, y≠z ∧ shows (some y) t=1 := by
    intro t;cases t <;> rename_i v <;> revert v <;> decide
  obtain ⟨y,hy,hm⟩ := p _ _ n
  exact ne (nonvary (ha _ hy) ⟨hb,hm⟩ ⟨hx,by rw [hc];exact (pair_mark _ _).mpr hy⟩)

end Ternary.Rosella
