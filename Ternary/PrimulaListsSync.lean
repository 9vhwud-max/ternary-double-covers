import Ternary.PrimulaSideLift

/-! Combine an agreeing list and a disagreeing list. -/
namespace Ternary.PrimulaLists
open Cycle Lift
set_option maxHeartbeats 23600000
set_option maxRecDepth 23606

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
theorem sync (x : Clan Eq U) (y : Clan Ne V) : Synced U V := by
  exact ⟨fun c v z w => read id z (x z w) c v,fun c v z w => read id z (y z w) c v⟩

end Ternary.PrimulaLists
