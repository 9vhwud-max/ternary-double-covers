import Ternary.RollerLiteral

/-! Transport a differing slot to the front without disturbing head patterns. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

structure Permutes (r : Motion j) : Prop where
  carries : Carries r
  slots : ∀ e, Plain e → Plain (r.tag e)
  same : ∀ e f, Parallel e f → Parallel (r.tag e) (r.tag f)

theorem still_ok (d) : Permutes (still d) :=
  ⟨stay _,fun _ h => h,fun _ _ h => h⟩

theorem raise_ok {r : Motion (j+1)} (h : Permutes r) : Permutes (raise r) := by
  refine ⟨elevated h.carries,?_,?_⟩
  · intro e he
    have t := h.slots e.2 he.2
    exact ⟨t.1,he.1,t.2⟩
  intro e f hf
  have t := h.same e.2 f.2 hf.2
  exact ⟨t.1,hf.1,t.2⟩

theorem mapped {r : Motion j} (p : Permutes r) (h : Simple C) : Simple (C.map r.tag) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact p.slots _ (h _ hf)

theorem place {e f : Sheet (j+1)} (hne : e≠f) :
    ∃ r : Motion (j+1), Permutes r ∧ (r.tag e).1≠(r.tag f).1 := by
  induction j with
  | zero =>
    exact ⟨still _,still_ok _,fun eq => hne (Prod.ext eq (by
      change (e.2 : Unit)=f.2;exact @Subsingleton.elim Unit _ _ _))⟩
  | succ j ih =>
    by_cases b : e.1=f.1
    · obtain ⟨r,h,g⟩ := ih (fun x => hne (Prod.ext b x))
      exact ⟨raise r,raise_ok h,g⟩
    exact ⟨still _,still_ok _,b⟩

theorem place_free {e f : Sheet (j+1)} (hne : ¬Parallel e f) :
    ∃ r : Motion (j+1), Permutes r ∧ Different (r.tag e) (r.tag f) := by
  induction j with
  | zero => exact ⟨still _,still_ok _,fun h => hne ⟨h,trivial⟩⟩
  | succ j ih =>
    by_cases b : e.1=none ↔ f.1=none
    · obtain ⟨r,h,g⟩ := ih (fun x => hne ⟨b,x⟩)
      exact ⟨raise r,raise_ok h,g⟩
    exact ⟨still _,still_ok _,b⟩

end Ternary.Roller
