import Ternary.TraceCountBoundary

/-! Any readings, including interior ones, pay the exterior price. -/
namespace Ternary.TraceLink
open Cycle Lift
set_option maxHeartbeats 10460000
set_option maxRecDepth 10466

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
open TraceCount (sealedList correction)
theorem nil (h : All L) (z : ∀ _ : ι, False) : L=[] := by
  cases L with
  | nil => rfl
  | cons i _ => exact False.elim (z i)

theorem need (d : Thin w) (h : All L) (t : Reads w B) :
    2^n+correction w L≤(sealedList w L).length+B.length := by
  by_cases e : ∃ _ : ι, True
  · obtain ⟨i,_⟩ := e
    obtain ⟨r,m⟩ := TraceEven.select w i
    have b := TraceWeights.lower d h m t
    have u := TraceCount.eraseRoot h m
    omega
  have z : ∀ _ : ι, False := fun i => e ⟨i,trivial⟩
  obtain ⟨s,c,a⟩ := TraceCount.empty z w
  rw [nil h z,c,s,List.length_nil]
  have v : Total Even B := fun f p q x => TraceFace.zero (t f p q) (a x)
  simpa using TraceSpan.large v

end Ternary.TraceLink
