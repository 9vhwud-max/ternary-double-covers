import Ternary.TraceLinkSupply

/-! Sharp exterior rank with no nonemptiness or orientation assumption. -/
namespace Ternary.TraceSpace
open Cycle Lift
set_option maxHeartbeats 10470000
set_option maxRecDepth 10476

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
theorem balance (d : Thin w) (h : All L) (a : Outside w D)
    (f : Free Even D) (t : Reads w D) :
    (sealedList w L).length+D.length=2^n+correction w L :=
  Nat.le_antisymm (TraceLink.supply d h a f) (TraceLink.need d h t)

theorem rank (d : Thin w) (h : All L) :
    ∃ D, Outside w D ∧ Free Even D ∧ Reads w D ∧
      (sealedList w L).length+D.length=2^n+correction w L := by
  obtain ⟨D,f,a,t⟩ := TraceSpan.prune w
  exact ⟨D,a,f,t,balance d h a f t⟩

end Ternary.TraceSpace
