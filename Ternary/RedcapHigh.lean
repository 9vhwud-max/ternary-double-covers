import Ternary.RedcapMiddle

/-! Costs at depths six and seven. -/
namespace Ternary.Redcap
open Lower Chart
set_option maxHeartbeats 5690000
set_option maxRecDepth 5696

open Meadowlark Copperbird
open Joint hiding row
open Xenicus Sapayoa
variable {d : Nat} {B : List (Box (d+2))}
open Shama

theorem layer6 {L : List (Box 8)} (h : StarLit L) :
    252≤14*C L 0+14*C L 1+8*C L 2+3*C L 3 := by
  let g := fun n : Nat => if n=0 then 14 else if n=1 then 14 else if n=2 then 8 else if n=3 then 3 else 0
  have r := tariff h [0,0,0,0,0,0,1] g 252 50400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_eight L g] at r
  simp [g] at r
  omega

theorem layer7 {L : List (Box 8)} (h : StarLit L) :
    72≤12*C L 0+10*C L 1+3*C L 2 := by
  let g := fun n : Nat => if n=0 then 12 else if n=1 then 10 else if n=2 then 3 else 0
  have r := tariff h [0,0,0,0,0,0,0,1] g 72 16800
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_eight L g] at r
  simp [g] at r
  omega

end Ternary.Redcap
