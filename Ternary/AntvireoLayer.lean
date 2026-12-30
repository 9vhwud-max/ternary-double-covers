import Ternary.AntvireoProfile

/-! Three different depths of the nonpoint tariff. -/
namespace Ternary.Antvireo
open Lower Chart
set_option maxHeartbeats 5630000
set_option maxRecDepth 5636

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch
open Blacktop

theorem rank_two {L : List (Box 4)} (h : StarLit L) :
    54≤3*C L 0+4*C L 1+4*C L 2+3*C L 3 := by
  let g := fun n : Nat => if n=0 ∨ n=3 then 3 else if n=1 ∨ n=2 then 4 else 0
  have r := tariff h [0,0,1] g 54 50400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_four L g] at r
  simp [g] at r
  omega

theorem rank_high {L : List (Box 4)} (h : StarLit L) :
    12≤2*C L 0+2*C L 1+C L 2 := by
  let g := fun n : Nat => if n≤1 then 2 else if n=2 then 1 else 0
  have r := tariff h [0,0,0,1] g 12 50400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_four L g] at r
  simp [g] at r
  omega

theorem rank_last {L : List (Box 4)} (h : StarLit L) :
    6≤3*C L 0+2*C L 1 := by
  let g := fun n : Nat => if n=0 then 3 else if n=1 then 2 else 0
  have r := tariff h [0,0,0,0,1] g 6 8400
    (by decide) rfl (by decide +kernel) (by decide +kernel)
  rw [rank_four L g] at r
  simp [g] at r
  omega

end Ternary.Antvireo
