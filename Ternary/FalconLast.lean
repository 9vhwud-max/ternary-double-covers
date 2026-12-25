import Ternary.FalconRound

/-! Rounded section bound in dimension 9. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

def mix9 : Quote 9 :=
  ((((((P.lift.lift.lift.scale 2793).plus (p7.lift.lift.scale 13965)).plus
    (p8.lift.scale 36202)).plus (q8.lift.scale 37866)).plus
    (p9.scale 281750)).plus (q9.scale 1164142)).plus
    (dp8.lift.scale 167580)

set_option maxHeartbeats 14000000 in
theorem at9 : Depth 9 794 :=
  round_down mix9 (1173060*256) 1173060 794 (by decide +kernel) (by decide +kernel)

def dp9 := from_depth at9

theorem lower9 {L : List (Box 9)} (h : Double L) : 511 ≤ L.length := by
  have := sections (d:=8) (m:=273) (fun _ g => Wigeon.lower8 g) h
  have := at9 L h
  omega

end Ternary.Falcon
