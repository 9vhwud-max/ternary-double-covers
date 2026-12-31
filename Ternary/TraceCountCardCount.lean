import Ternary.TraceCasesFree

/-! Deleting the distinguished occurrence from the sealed list. -/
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
noncomputable def sealedList (w : ι → Pt n) (L : List ι) :=
  L.filter (fun i => decide (Sealed w i))

theorem has : i∈sealedList w L ↔ i∈L ∧ Sealed w i := by
  simp [sealedList]

open Classical in
noncomputable def drop (w : ι → Pt n) (r : ι) (L : List ι) :=
  if r∈L ∧ Sealed w r then 1 else 0

theorem count (w : ι → Pt n) (r : ι) (u : L.Nodup) :
    (keys w r L).length+drop w r L=(sealedList w L).length := by
  classical
  induction L with
  | nil => simp [keys,sealedList,drop]
  | cons i L ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp u
    specialize ih t
    by_cases b : i=r
    · subst i
      by_cases z : Sealed w r <;>
        simp [keys,sealedList,drop,e,z] at ih ⊢ <;> omega
    by_cases z : Sealed w i <;>
      simp [keys,sealedList,drop,z,b,Ne.symm b] at ih ⊢ <;> omega

end Ternary.TraceCount
