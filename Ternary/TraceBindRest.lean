import Ternary.TraceBindIndex

/-! The positive residual points are exactly the exterior. -/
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
theorem covered (h : All L) (g : Double (family w L++R)) :
    Twice w x ↔ tally R (point x)=0 := by
  have c := count g x
  constructor
  · rintro ⟨i,j,v,b,t⟩
    have a : 2≤(owners w L x).length := TraceSlot.many
      ((TraceSlot.has h).mpr b) ((TraceSlot.has h).mpr t) v
    omega
  intro e
  obtain ⟨i,j,v,b,t⟩ := distinct (TraceSlot.distinct h w x) (by omega)
  exact ⟨i,j,v,(TraceSlot.has h).mp b,(TraceSlot.has h).mp t⟩

theorem positive (h : All L) (g : Double (family w L++R)) :
    ¬Twice w x ↔ 0<tally R (point x) := by
  rw [covered h g]
  omega

end Ternary.TraceBind
