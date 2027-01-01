import Ternary.AsphodelCoverSharpScale

/-! A small enough cover must have many heavy windows. -/
namespace Ternary.AsphodelCover
open Cycle Lift
set_option maxHeartbeats 16180000
set_option maxRecDepth 16186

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
open AsphodelPrice
open AsphodelBudget
open AsphodelSide
open AsphodelIndex
open AsphodelRadius
open AsphodelSample
/-- Necessary heavy concentration above any prescribed saving. -/
theorem forced_heavy (h : Double L) (hq : 0<q) (e : q^4≤d)
    (small : 26000*d*L.length<q*2^d) :
    mass L<q^5*haze L := by
  exact Nat.lt_of_not_ge fun b => Nat.not_le_of_gt small (tradeoff h hq e b)

end Ternary.AsphodelCover
