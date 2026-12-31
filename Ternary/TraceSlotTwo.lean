import Ternary.TraceSlotOwners

/-! What at most two entries imply about distinct indices. -/
namespace Ternary.TraceSlot
open Cycle Lift
set_option maxHeartbeats 10510000
set_option maxRecDepth 10516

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
theorem many (q : i∈L) (p : j∈L) (v : i≠j) : 2≤L.length := by
  cases L with
  | nil => simp at p
  | cons a L =>
    cases L with
    | nil => simp at q p; exact False.elim (v (q.trans p.symm))
    | cons => simp

theorem only (e : L.length≤2) (q : i∈L) (p : j∈L)
    (t : k∈L) (v : i≠j) : k=i ∨ k=j := by
  have b : L.length=2 := Nat.le_antisymm e (many q p v)
  match L with
  | [a,b] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q p t
    rcases q with rfl|rfl <;> rcases p with rfl|rfl <;>
      simp_all [or_comm]
  | [] => contradiction
  | [_] => simp at b
  | _::_::_::_ => simp at b

end Ternary.TraceSlot
