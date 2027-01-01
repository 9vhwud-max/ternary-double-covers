import Ternary.AsphodelSideAbove

/-! A bound for every window of the cover. -/
namespace Ternary.AsphodelIndex
open Cycle Lift
set_option maxHeartbeats 16150000
set_option maxRecDepth 16156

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
/-- A whole-window estimate, not just a bound on the retained lines. -/
theorem full_cost (h : Double L) (ht : 0<t) (g : d^3≤t^4)
    (p : d^5*haze L≤t^5*mass L) :
    4^d ≤ 13000*t*mass L := by
  by_cases e : t≤d
  · exact start_at_eleven h ⟨ht,e,g,p⟩
  exact above h ht (Nat.lt_of_not_ge e)

end Ternary.AsphodelIndex
