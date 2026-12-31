import Ternary.IbisAugmentBasis

/-! Two extensions can use a common tail once. -/
namespace Ternary.IbisUnion
open Cycle Lift
set_option maxHeartbeats 10790000
set_option maxRecDepth 10796

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
theorem glue (p : Reads (cup X Y) (A++C)) (q : Reads (cup X Z) (B++C)) :
    Reads (cup (cup X Y) Z) (A++(B++C)) := by
  intro F u m x h
  have t : Null (B++C) F := fun y e => m y (List.mem_append.mpr (Or.inr e))
  rcases IbisOrder.test.mp h with a|a
  · apply p _ u _ x a
    intro y e
    rcases List.mem_append.mp e with g|g
    · exact m y (List.mem_append.mpr (Or.inl g))
    exact t y (List.mem_append.mpr (Or.inr g))
  exact q _ u t x (IbisOrder.test.mpr (Or.inr a))

end Ternary.IbisUnion
