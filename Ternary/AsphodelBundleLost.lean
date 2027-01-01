import Ternary.AsphodelEntryToken

/-! Cover each original receipt by a retained one or a sibling. -/
namespace Ternary.AsphodelBundle
open Cycle Lift
set_option maxHeartbeats 16060000
set_option maxRecDepth 16066

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
open AsphodelEntry
noncomputable def lossAt (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :=
  sum3 (fun a => pickup k a (token L R k) v)

theorem lost_slot (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :
    tick L v k ≤ slot L R v k + lossAt L R k v := by
  by_cases a : crest L k v≤R
  · rw [slot,band,yes a,Nat.one_mul]
    exact Nat.le_add_right ..
  by_cases p : tick L v k=1
  · obtain ⟨x,hx⟩ := letter (tick_live p)
    have e := one3 (fun x => pickup k x (token L R k) v) x
    rw [pickup,ite_eq_left hx] at e
    rw [p]
    exact Nat.le_trans (Nat.le_trans (source_token (Nat.lt_of_not_ge a) p) e) (Nat.le_add_left ..)
  have := tick_le L v k
  omega

end Ternary.AsphodelBundle
