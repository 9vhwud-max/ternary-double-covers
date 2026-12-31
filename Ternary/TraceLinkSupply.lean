import Ternary.TraceLinkNeed

/-! Every independent exterior list satisfies the reverse bound. -/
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
theorem supply (d : Thin w) (h : All L) (b : Outside w D) (f : Free Even D) :
    (sealedList w L).length+D.length≤2^n+correction w L := by
  by_cases e : ∃ _ : ι, True
  · obtain ⟨i,_⟩ := e
    obtain ⟨r,m⟩ := TraceEven.select w i
    have t := TraceCases.upper d h r b f
    have u := TraceCount.eraseRoot h m
    omega
  have z : ∀ _ : ι, False := fun i => e ⟨i,trivial⟩
  obtain ⟨s,c,_⟩ := TraceCount.empty z w
  rw [nil h z,c,s,List.length_nil]
  simpa using TraceSpan.small f

theorem compare (d : Thin w) (h : All L) (b : Outside w D) (f : Free Even D)
    (t : Reads w B) : D.length≤B.length := by
  have v := supply d h b f
  have e := need d h t
  omega

end Ternary.TraceLink
