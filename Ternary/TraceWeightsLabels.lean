import Ternary.TraceBasisSites

/-! Recovering every coefficient by testing the root faces. -/
namespace Ternary.TraceWeights
open Cycle Lift
set_option maxHeartbeats 10430000
set_option maxRecDepth 10436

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
theorem labels (d : Thin w) (h : All L) (m : Anchor w r)
    (p : Even F) (s : Inside w F) (v : Null ((keys w r L).map (site w r)) F)
    (i : ι) : color w F r i=false := by
  by_cases u : i=r
  · subst i; exact TraceFace.root _ _ _
  by_cases a : Sealed w i
  · rw [TraceBasis.reading u]
    exact v _ (List.mem_map.mpr ⟨i,(TraceBasis.exactKeys h).mpr ⟨a,u⟩,rfl⟩)
  exact (TraceEven.basis d h p s m).1 i a

theorem zero (d : Thin w) (p : Even F) (s : Inside w F)
    (r : ι) (a : ∀ i, color w F r i=false) (x : Pt n) : F x=false := by
  by_cases b : Twice w x
  · obtain ⟨i,j,q,l,t⟩ := b
    rw [←TraceFace.recover d p s q l t r,a i,a j]
    rfl
  exact TraceFace.zero s b

end Ternary.TraceWeights
