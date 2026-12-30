import Ternary.RedcapRank

/-! Costs at depths two and three. -/
namespace Ternary.Redcap
open Lower Chart
set_option maxHeartbeats 5690000
set_option maxRecDepth 5696

open Meadowlark Copperbird
open Joint hiding row
open Xenicus Sapayoa
variable {d : Nat} {B : List (Box (d+2))}
open Shama

theorem layer2 {L : List (Box 8)} (h : StarLit L) :
    2143260≤1470*C L 0+2450*C L 1+3780*C L 2+5775*C L 3+8400*C L 4+11088*C L 5+12960*C L 6+11200*C L 7 := by
  let g := fun n : Nat => if n=0 then 1470 else if n=1 then 2450 else if n=2 then 3780 else if n=3 then 5775 else
    if n=4 then 8400 else if n=5 then 11088 else if n=6 then 12960 else if n=7 then 11200 else 0
  have r := tariff h [0,0,1] g 2143260 480
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_eight L g] at r
  simp [g] at r
  omega

theorem layer3 {L : List (Box 8)} (h : StarLit L) :
    476280≤980*C L 0+1470*C L 1+1925*C L 2+2450*C L 3+2800*C L 4+2576*C L 5+1600*C L 6 := by
  let g := fun n : Nat => if n=0 then 980 else if n=1 then 1470 else if n=2 then 1925 else if n=3 then 2450 else
    if n=4 then 2800 else if n=5 then 2576 else if n=6 then 1600 else 0
  have r := tariff h [0,0,0,1] g 476280 1440
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_eight L g] at r
  simp [g] at r
  omega

end Ternary.Redcap
