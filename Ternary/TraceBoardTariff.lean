import Ternary.TraceBoardNested

/-! A monotone statistic counting only sealed occurrences. -/
namespace Ternary.TraceBoard
open Cycle Lift
set_option maxHeartbeats 10480000
set_option maxRecDepth 10486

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

open TraceSpace (Rank)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {u z : Nat}
theorem price (d : Thin w) (h : All L) (e : Thin v) (k : All M)
    (g : Nested w v) :
    (sealedList w L).length+correction v M≤(sealedList v M).length+correction w L := by
  obtain ⟨u,a,y⟩ := TraceSpace.minimum d h
  obtain ⟨z,b,t⟩ := TraceSpace.minimum e k
  have m := antitone g a b
  omega

theorem invariant (d : Thin w) (h : All L) (e : Thin v) (k : All M)
    (g : ∀ x, Twice w x ↔ Twice v x) :
    (sealedList w L).length+correction v M=(sealedList v M).length+correction w L :=
  Nat.le_antisymm (price d h e k fun x => (g x).mp) (price e k d h fun x => (g x).mpr)

end Ternary.TraceBoard
