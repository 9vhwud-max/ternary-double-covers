import Ternary.TraceStarSplit

/-! Give the separated occurrences distinct finite indices. -/
namespace Ternary.TraceStar
open Cycle Lift
set_option maxHeartbeats 10530000
set_option maxRecDepth 10536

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
def word (A : List (Pt n)) (i : Fin A.length) : Pt n := A[i]

def ids (A : List (Pt n)) := List.finRange A.length

theorem all (A : List (Pt n)) : All (ids A) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

theorem map (A : List (Pt n)) : family (word A) (ids A)=A.map pair := by
  apply List.ext_getElem
  · simp [family,ids]
  intro i h k
  simp [family,ids,word]

theorem actual (g : Double P) :
    ∃ A : List (Pt n), ∃ R, P.Perm (family (word A) (ids A)++R) ∧ Loose R ∧
      Double (family (word A) (ids A)++R) ∧ P.length=(ids A).length+R.length := by
  obtain ⟨A,R,q,h⟩ := separate P
  rw [←map A] at q
  exact ⟨A,R,q,h,transfer g q,by simpa [family] using q.length_eq⟩

end Ternary.TraceStar
