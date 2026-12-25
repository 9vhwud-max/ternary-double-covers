import Ternary.EgretLevel12

/-! Rounded depth and cardinality in dimension 13. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot13 : Quote 13 :=
  ((((((((Wigeon.line 13).scale 670797270320278464).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.scale 27124084244429568)).plus
    (p9.lift.lift.lift.lift.scale 467269657310)).plus
    (q9.lift.lift.lift.lift.scale 8670705681186)).plus
    (q8.lift.lift.lift.lift.lift.scale 7833975904)).plus
    (p7.lift.lift.lift.lift.lift.lift.scale 12633889218)).plus
    (P.lift.lift.lift.lift.lift.lift.lift.scale 874357175)).plus
    ((from_depth depth10).lift.lift.lift.scale 1262073273440)

set_option maxHeartbeats 28000000 in
theorem depth13 : Depth 13 21821 :=
  round_down pot13 (1249452540705600*4096) 1249452540705600 21821 (by decide +kernel) (by decide +kernel)

theorem size13 {L : List (Box 13)} (h : Double L) : 6462 ≤ L.length := by
  have := sections (d:=12) (m:=3417) (fun _ g => size12 g) h
  have := depth13 L h
  omega

end Ternary.Egret
