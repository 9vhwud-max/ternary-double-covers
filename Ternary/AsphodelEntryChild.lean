import Ternary.AsphodelGradeSiblings

/-! A rejected line contains a high-degree letter. -/
namespace Ternary.AsphodelEntry
open Cycle Lift
set_option maxHeartbeats 16050000
set_option maxRecDepth 16056

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
theorem tall_letter (p : R<crest L k v) :
    ∃ a, R≤degree L (child v k a) := by
  unfold crest at p
  by_cases e : R≤degree L (child v k 0)
  · exact ⟨0,e⟩
  by_cases f : R≤degree L (child v k 1)
  · exact ⟨1,f⟩
  exact ⟨2,by omega⟩

end Ternary.AsphodelEntry
