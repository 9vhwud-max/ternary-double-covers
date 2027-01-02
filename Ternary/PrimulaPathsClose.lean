import Ternary.PrimulaSingleSplit

/-! List the cyclic walks with both possible starts. -/
namespace Ternary.PrimulaPaths
open Cycle Lift
set_option maxHeartbeats 23650000
set_option maxRecDepth 23656

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
open PrimulaSolid
open PrimulaSingle
def wheel (d : Nat) := paths d false false ++ paths d true false

theorem wheel_clan (d : Nat) : Clan Ne (wheel d) :=
  PrimulaSide.join (clan_paths _ _ _) (clan_paths _ _ _)

end Ternary.PrimulaPaths
