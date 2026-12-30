import Ternary.RedcapLow

/-! Costs at depths four and five. -/
namespace Ternary.Redcap
open Lower Chart
set_option maxHeartbeats 5690000
set_option maxRecDepth 5696

open Meadowlark Copperbird
open Joint hiding row
open Xenicus Sapayoa
variable {d : Nat} {B : List (Box (d+2))}
open Shama

theorem layer4 {L : List (Box 8)} (h : StarLit L) :
    85050≤525*C L 0+700*C L 1+750*C L 2+750*C L 3+600*C L 4+288*C L 5 := by
  let g := fun n : Nat => if n=0 then 525 else if n=1 then 700 else if n=2 then 750 else if n=3 then 750 else
    if n=4 then 600 else if n=5 then 288 else 0
  have r := tariff h [0,0,0,0,1] g 85050 3360
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_eight L g] at r
  simp [g] at r
  omega

theorem layer5 {L : List (Box 8)} (h : StarLit L) :
    4536≤84*C L 0+98*C L 1+81*C L 2+57*C L 3+24*C L 4 := by
  let g := fun n : Nat => if n=0 then 84 else if n=1 then 98 else if n=2 then 81 else if n=3 then 57 else
    if n=4 then 24 else 0
  have r := tariff h [0,0,0,0,0,1] g 4536 16800
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_eight L g] at r
  simp [g] at r
  omega

end Ternary.Redcap
