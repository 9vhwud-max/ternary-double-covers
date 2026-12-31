import Ternary.TracePointHit

/-! The list of actual owners counts a tally with repetitions. -/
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
def family (w : ι → Pt n) (L : List ι) := L.map fun i => pair (w i)

open Classical in
noncomputable def owners (w : ι → Pt n) (L : List ι) (x : Pt n) :=
  L.filter fun i => decide (Hit (w i) x)

theorem has (h : All L) : i∈owners w L x ↔ Hit (w i) x := by
  simp [owners,h.has]

theorem distinct (h : All L) (w : ι → Pt n) (x : Pt n) :
    (owners w L x).Nodup :=
  List.Nodup.sublist List.filter_sublist h.unique

theorem tallyOwners (w : ι → Pt n) (L : List ι) (x : Pt n) :
    tally (family w L) (point x)=(owners w L x).length := by
  classical
  induction L with
  | nil => rfl
  | cons i L ih =>
    change hit (pair (w i)) (point x)+tally (family w L) (point x)=_
    rw [ih]
    by_cases c : Hit (w i) x
    · simp [iffHit.mp c, owners,c,Nat.add_comm]
    simp [TracePoint.miss c,owners,c]

end Ternary.TraceSlot
