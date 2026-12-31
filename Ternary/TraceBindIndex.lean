import Ternary.TraceSlotTwo

/-! Deriving thinness from an actual double cover. -/
namespace Ternary.TraceBind
open Cycle Lift
set_option maxHeartbeats 10520000
set_option maxRecDepth 10526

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
open TraceCount (sealedList correction)
open TraceSpace (Rank)
variable {R P : List (Box n)} {A : List (Pt n)}
open TracePoint (point pair iffHit)
open TraceSlot (family owners tallyOwners)
theorem distinct (u : L.Nodup) (z : L.length=2) :
    ∃ i j, i≠j ∧ i∈L ∧ j∈L := by
  match L with
  | [a,b] =>
    have q := (List.nodup_cons.mp u).1
    exact ⟨a,b,fun e => q (List.mem_singleton.mpr e),by simp,by simp⟩
  | [] => simp at z
  | [_] => simp at z
  | _::_::_::_ => simp at z

theorem count (g : Double (family w L++R)) (x : Pt n) :
    (owners w L x).length + tally R (point x)=2 := by
  have v := g (point x)
  rw [count_join,tallyOwners] at v
  exact v

theorem thin (h : All L) (g : Double (family w L++R)) : Thin w := by
  intro x i j k u m z a
  have c := count g x
  exact TraceSlot.only (L:=owners w L x) (by omega) ((TraceSlot.has h).mpr m)
    ((TraceSlot.has h).mpr z) ((TraceSlot.has h).mpr a) u

end Ternary.TraceBind
