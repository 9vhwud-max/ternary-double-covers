import Ternary.FalconLast

/-! Rounded section bound in dimension 10. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

def mix10 : Quote 10 :=
  (((((((P.lift.lift.lift.lift.scale 931).plus ((line 10).scale 174143648)).plus
    (p7.lift.lift.lift.scale 5586)).plus (p8.lift.lift.scale 26128)).plus
    (q8.lift.lift.scale 16668)).plus (p9.lift.scale 149744)).plus
    (q9.lift.scale 921592)).plus (dp9.lift.scale 391020)

set_option maxHeartbeats 14000000 in
theorem at10 : Depth 10 1910 :=
  round_down mix10 (3128160*512) 3128160 1910 (by decide +kernel) (by decide +kernel)

def dp10 := from_depth at10

theorem lower10 {L : List (Box 10)} (h : Double L) : 958 ≤ L.length := by
  have := sections (d:=9) (m:=511) (fun _ g => Ternary.Falcon.lower9 g) h
  have := at10 L h
  omega

end Ternary.Falcon
