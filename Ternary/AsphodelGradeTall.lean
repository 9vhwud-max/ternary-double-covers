import Ternary.AsphodelOrderEnergy

/-! Count the original high-degree receipts. -/
namespace Ternary.AsphodelGrade
open Cycle Lift
set_option maxHeartbeats 16040000
set_option maxRecDepth 16046

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
noncomputable def tall (L : List (Box d)) (R : Nat) (v : Window d) :=
  test (R ≤ degree L v) * degree L v

noncomputable def tailMass (L : List (Box d)) (R : Nat) := Brant.tally (tall L R)

noncomputable def token (L : List (Box d)) (R : Nat) (k : Fin d) (v : Window d) :=
  test (R ≤ degree L v) * tick L v k

theorem token_total (L : List (Box d)) (R : Nat) :
    sumI (fun k => Brant.tally (token L R k))=tailMass L R := by
  rw [←tally_axes (fun v k => token L R k v)]
  unfold tailMass tall
  simp only [token,sumI_mul,degree]

end Ternary.AsphodelGrade
