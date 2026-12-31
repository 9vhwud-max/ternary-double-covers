import Ternary.TraceSpaceMinimum

/-! Comparing two families on the same cube by containment of double points. -/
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
def Nested (w : ι → Pt n) (v : κ → Pt n) :=
  ∀ x, Twice w x → Twice v x

theorem reuse (g : Nested w v) (a : Reads w B) : Reads v B :=
  fun f p q x e => g x (a f p q x e)

theorem transfer (g : Nested w v) (a : Outside v D) : Outside w D :=
  fun x m h => a x m (g x h)

theorem antitone (g : Nested w v) (a : Rank w u) (b : Rank v z) : z≤u := by
  obtain ⟨D,_,_,t,rfl⟩ := a.1
  exact b.2.1 _ (reuse g t)

end Ternary.TraceBoard
