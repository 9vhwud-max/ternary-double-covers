import Ternary.TraceBoardTariff

/-! A newly exposed even coordinate forces strict monotonicity. -/
namespace Ternary.TraceResult
open Cycle Lift
set_option maxHeartbeats 10490000
set_option maxRecDepth 10496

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
open TraceBoard (Nested)
theorem strict (g : Nested w v) (a : Rank w u) (b : Rank v z)
    (p : Even F) (s : Inside v F) (t : F x=true) (m : ¬Twice w x) :
    z<u := by
  obtain ⟨D,c,f,_,rfl⟩ := b.1
  have h : Outside w (x::D) := by
    intro y r
    rcases List.mem_cons.mp r with q|q
    · subst y; exact m
    exact TraceBoard.transfer g c y q
  have j : Free Even (x::D) :=
    ⟨⟨F,p,t,fun y k => TraceFace.zero s (c y k)⟩,f⟩
  exact a.2.2 _ h j

theorem same (g : Nested w v) (a : Rank w u) (b : Rank v u)
    (p : Even F) : Inside w F ↔ Inside v F := by
  refine ⟨fun t y r => g y (t y r),?_⟩
  intro s y r
  exact Classical.byContradiction fun m => Nat.lt_irrefl _ (strict g a b p s r m)

end Ternary.TraceResult
