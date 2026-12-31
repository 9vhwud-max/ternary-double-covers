import Ternary.TraceCountCardCount

/-! A root-free formula including the empty family. -/
namespace Ternary.TraceCount
open Cycle Lift
set_option maxHeartbeats 10450000
set_option maxRecDepth 10456

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceBasis (site keys)
open Classical in
noncomputable def correction (w : ι → Pt n) (L : List ι) :=
  if L≠[] ∧ ∀ i, Sealed w i then 1 else 0

theorem eraseRoot (h : All L) (m : Anchor w r) :
    (keys w r L).length+correction w L=(sealedList w L).length := by
  have e : L≠[] := by
    intro l
    have v := h.has r
    simp [l] at v
  have t : drop w r L=correction w L := by
    rcases m with b|b
    · simp [drop,correction,h.has,e,b]
    have k : ¬∀ i, Sealed w i := fun q => b (q r)
    simp [drop,correction,k,b]
  rw [←t,count w r h.unique]

theorem empty (z : ∀ _ : ι, False) (w : ι → Pt n) :
    sealedList w []=[] ∧ correction w []=0 ∧
    ∀ x, ¬Twice w x := by
  refine ⟨rfl,by simp [correction],?_⟩
  rintro x ⟨i,_⟩
  exact z i

end Ternary.TraceCount
