import Ternary.AsphodelReachSite

/-! The retained energy bounds a lower degree tail. -/
namespace Ternary.AsphodelReach
open Cycle Lift
set_option maxHeartbeats 16090000
set_option maxRecDepth 16096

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
/-- A comparison of arbitrary cutoffs. The second is not chosen from the data. -/
theorem compare_tails (L : List (Box d)) (R S : Nat) :
    16*R*tailMass L R ≤ 25*energyR L S + 60*R*tailMass L S := by
  have a := census_mono 1 1 (site_loss L R S)
  simp only [census_add,census_mul] at a
  have e := Nat.mul_le_mul_left (20*R) (all_loss L S)
  apply Nat.le_trans a
  apply Nat.add_le_add (Nat.le_refl _)
  exact Nat.le_trans e (by simp only [tailMass,Brant.tally];grind)

end Ternary.AsphodelReach
