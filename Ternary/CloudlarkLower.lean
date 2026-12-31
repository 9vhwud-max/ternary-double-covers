import Ternary.CloudlarkBarrier

/-! The invariant lower bound and the cost of other corner counts. -/
namespace Ternary.Cloudlark
open Cycle Lift
set_option maxHeartbeats 6710000
set_option maxRecDepth 6716

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Ladybird
variable {d : Nat} {L : List Tile}

theorem invariant_lower (w : 6≤d) (x : Exact d L) (y : Symmetric L) :
    2*2^d ≤ L.length := by
  by_cases b : L.length < 2*2^d
  · have p := (Blossomwing.bounds (by omega) x y b).1
    have q := few_gap w x y p
    omega
  omega

theorem lower {A : List (Box d)} (w : 6≤d) (x : Double A) (y : Symmetric (rows A)) :
    2*2^d ≤ A.length := by
  have z := invariant_lower w (of_cover x) y
  rw [count_rows] at z
  exact z

theorem close_corners (w : 6≤d) (x : Exact d L) (y : Symmetric L)
    (l : L.length < 2*2^d+d) : (L.map (pureCost d)).sum=2 := by
  by_cases p : (L.map (pureCost d)).sum ≤ 1
  · have q := few_gap w x y p
    omega
  have t : 5≤d := by omega
  have c := simple_balance (by omega) x (fun _ k => simple (shape t x y k))
  have r := linear_gap d w
  by_cases f : 3 ≤ (L.map (pureCost d)).sum
  · have j := Nat.mul_le_mul_left (2^d) f
    omega
  omega

end Ternary.Cloudlark
