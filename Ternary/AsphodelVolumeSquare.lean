import Ternary.AsphodelLayerGlobal

/-! A square with coefficients two and five. -/
namespace Ternary.AsphodelVolume
open Cycle Lift
set_option maxHeartbeats 16080000
set_option maxRecDepth 16086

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
theorem cross_term (a b : Nat) : 20*a*b≤4*a^2+25*b^2 := by
  by_cases h : 2*a≤5*b
  · obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le h
    have p := congrArg (fun x => x^2) h
    have q := congrArg (fun x => x*a) h
    grind
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  have p := congrArg (fun x => x^2) h
  have q := congrArg (fun x => x*b) h
  grind

end Ternary.AsphodelVolume
