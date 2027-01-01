import Ternary.AsphodelLocalDescent

/-! Descend from the empty tail. -/
namespace Ternary.AsphodelPrice
open Cycle Lift
set_option maxHeartbeats 16120000
set_option maxRecDepth 16126

open Lower Chart Plover Heron Pine Auk Brant Tigerfinch
open AsphodelLow AsphodelFans AsphodelLimit AsphodelOrder
open Lightwing (pickup pickup_cost)
variable {d t M H r R q s U Y : Nat} {L : List (Box d)} {v z : Window d}
variable {i k : Fin d} {a : Ink}
open Whiteneck Violetcap Specklewing Moorhen Olivewing Bluehood Redcrest
open AsphodelGrade
open AsphodelEntry
open AsphodelBundle
open AsphodelLayer
open AsphodelVolume
open AsphodelReach
open AsphodelLine
open AsphodelLocal
theorem backwards (d : Nat) (P : Nat → Prop) (base : ∀ r, d<r → P r)
    (step : ∀ r, 0<r → P (5*r) → P r) (r : Nat) (hr : 0<r) : P r := by
  suffices ∀ n r, 0<r → d<r+n → P r by
    exact this d r hr (by omega)
  intro n
  induction n with
  | zero => intro z _ h; exact base z h
  | succ n ih =>
    intro z hz h
    exact step z hz (ih (5*z) (by omega) (by omega))

end Ternary.AsphodelPrice
