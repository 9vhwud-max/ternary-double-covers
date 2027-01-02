import Ternary.PrimulaColourRead

/-! Pass a common relation through a list of occurrences. -/
namespace Ternary.PrimulaSide
open Cycle Lift
set_option maxHeartbeats 23590000
set_option maxRecDepth 23596

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
def Clan (R : Bool → Bool → Prop) (L : List (Box d)) :=
  ∀ z∈L, row R z

theorem join (h : Clan R L) (e : Clan R M) : Clan R (L++M) := by
  intro z v
  rcases List.mem_append.mp v with t|t
  · exact h _ t
  exact e _ t

theorem unit (R : Bool → Bool → Prop) (L : List (Box 0)) : Clan R L :=
  fun _ _ => True.intro

end Ternary.PrimulaSide
