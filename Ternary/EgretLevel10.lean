import Ternary.EgretEight

/-! Rounded depth and cardinality in dimension 10. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot10 : Quote 10 :=
  ((((((((Wigeon.line 10).scale 174143648).plus
    (p9.lift.scale 149744)).plus
    (q9.lift.scale 921592)).plus
    (p8.lift.lift.scale 26128)).plus
    (q8.lift.lift.scale 16668)).plus
    (p7.lift.lift.lift.scale 5586)).plus
    (P.lift.lift.lift.lift.scale 931)).plus
    ((from_depth nine).lift.scale 391020)

set_option maxHeartbeats 28000000 in
theorem depth10 : Depth 10 1944 :=
  round_down pot10 (3128160*512) 3128160 1944 (by decide +kernel) (by decide +kernel)

theorem size10 {L : List (Box 10)} (h : Double L) : 962 ≤ L.length := by
  have := sections (d:=9) (m:=512) (fun _ g => Canary.lower9 g) h
  have := depth10 L h
  omega

end Ternary.Egret
