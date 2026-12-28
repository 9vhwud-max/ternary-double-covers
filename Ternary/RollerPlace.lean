import Ternary.RollerShort

/-! Exhibit a literal unless the whole list can be replaced by one permission. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem marked_cut {a b : Nat} (x : Fin 3)
    (hh : Limit (cutSheets (some x) E) (cutSheets (some x) R) a)
    (hl : ∀ v, v≠x → Limit (cutSheets (some v) E) (cutSheets (some v) R) b) :
    Letters E R (a+2*b) := by
  refine ⟨fun v => if v=x then a else b,?_,?_⟩
  · have g : ∀ y : Fin 3, y=0 ∨ y=1 ∨ y=2 := by decide
    rcases g x with rfl|rfl|rfl <;> simp <;> omega
  intro v
  dsimp only
  split
  · subst v;exact hh
  exact hl v (by assumption)

theorem level {a : Nat}
    (h : ∀ v, Limit (cutSheets (some v) E) (cutSheets (some v) R) a) :
    Letters E R (3*a) :=
  ⟨fun _ => a,by change a+a+a≤3*a;omega,h⟩

theorem compress_labels (h : ¬∃ e∈W, ∃ f∈W, e≠f) :
    ∃ Q : List (Sheet j), W ⊆ Q ∧ (Simple W → Simple Q ∧ Q.length≤1) := by
  cases W with
  | nil => exact ⟨[],fun _ h => h,fun w => ⟨w,by simp⟩⟩
  | cons e W =>
    refine ⟨[e],?_,fun hs => ⟨?_,by simp⟩⟩
    · intro f hf
      have eq : e=f := Classical.byContradiction (fun ne => h ⟨e,List.mem_cons_self,f,hf,ne⟩)
      simp [eq]
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact hs _ List.mem_cons_self

def LiteralAt (E : List (Sheet (j+1))) :=
  ∃ e∈E, ∃ x, e.1=some (.one x)

theorem fixed_place (h : Simple E) (b : ∃ e∈E, ∃ f∈E, e≠f) :
    ∃ r : Motion (j+1), Permutes r ∧ LiteralAt (E.map r.tag) := by
  obtain ⟨e,he,f,hf,n⟩ := b
  obtain ⟨r,p,t⟩ := place n
  refine ⟨r,p,?_⟩
  have x : r.tag e ∈ E.map r.tag := List.mem_map.mpr ⟨_,he,rfl⟩
  have y : r.tag f ∈ E.map r.tag := List.mem_map.mpr ⟨_,hf,rfl⟩
  by_cases z : (r.tag e).1=none
  · exact ⟨_,y,literal (mapped p h) y (fun hf => t (z.trans hf.symm))⟩
  exact ⟨_,x,literal (mapped p h) x z⟩

end Ternary.Roller
