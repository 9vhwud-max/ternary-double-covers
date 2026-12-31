import Ternary.TraceResultHull

/-! Turning function coordinates into actual point and box words. -/
namespace Ternary.TracePoint
open Cycle Lift
set_option maxHeartbeats 10500000
set_option maxRecDepth 10506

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
def point : {n : Nat} → Pt n → Point n
  | 0, _ => ()
  | _+1, x => (x 0,point fun i => x i.succ)

def pair : {n : Nat} → Pt n → Box n
  | 0, _ => ()
  | _+1, x => (.omitOne (x 0),pair fun i => x i.succ)

theorem onto (u : Point n) : ∃ x : Pt n, point x=u := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,by cases u; rfl⟩
  | succ n ih =>
    obtain ⟨x,q⟩ := ih u.2
    refine ⟨TraceShell.grow u.1 x,?_⟩
    rw [point]
    simp only [TraceShell.head,TraceShell.tail,q]
    rfl

end Ternary.TracePoint
