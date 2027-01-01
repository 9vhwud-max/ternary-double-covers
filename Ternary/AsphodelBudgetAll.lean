import Ternary.AsphodelBudgetSmall

/-! Recover every request after truncation. -/
namespace Ternary.AsphodelBudget
open Cycle Lift
set_option maxHeartbeats 16130000
set_option maxRecDepth 16136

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
theorem split_all (h : Double L) (R : Nat) :
    6*4^d ≤ (3+R)*mass L + 2*tailMass L R := by
  have a := census_mono 1 1 (small_or_tall h R)
  simp only [census_add,census_mul] at a
  have b := requests_total h
  rw [Nat.add_mul,Nat.add_assoc]
  exact Nat.le_trans b (Nat.add_le_add (Nat.le_refl _) a)

end Ternary.AsphodelBudget
