import Ternary.BrushtailRank

/-! Three rank functionals on the same star-lit cube. -/
namespace Ternary.Brushtail
open Lower Chart
set_option maxHeartbeats 5580000
set_option maxRecDepth 5586

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa

theorem first_three {L : List (Box 3)} (h : StarLit L) :
    162≤9*C L 0+14*C L 1+18*C L 2+18*C L 3 := by
  let g := fun n : Nat => if n=0 then 9 else if n=1 then 14 else 18
  have r := tariff h [0,1] g 162 8400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_three L g] at r
  simp [g] at r
  omega

theorem last_three {L : List (Box 3)} (h : StarLit L) :
    10≤2*C L 0+2*C L 1+C L 2 := by
  let g := fun n : Nat => if n≤1 then 2 else if n=2 then 1 else 0
  have r := tariff h [0,0,1,1] g 10 50400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_three L g] at r
  simp [g] at r
  omega

theorem middle_three {L : List (Box 3)} (h : StarLit L) :
    54≤9*C L 0+10*C L 1+6*C L 2 := by
  let g := fun n : Nat => if n=0 then 9 else if n=1 then 10 else if n=2 then 6 else 0
  have r := tariff h [0,0,1] g 54 8400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_three L g] at r
  simp [g] at r
  omega

theorem six_lost {L : List (Box 3)} (h : StarLit L) : C L 3+6≤L.length := by
  have := count_three L
  have := middle_three h
  omega

end Ternary.Brushtail
