import Ternary.AsphodelEntryChild

/-! One high-degree child certifies the loss. -/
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
theorem source_token (p : R<crest L k v) (g : tick L v k=1) :
    1≤trio k (token L R k) v := by
  obtain ⟨a,b⟩ := tall_letter p
  apply Nat.le_trans _ (one3 (fun a => token L R k (child v k a)) a)
  rw [token,yes b,trip g]
  exact Nat.le_refl _

end Ternary.AsphodelEntry
