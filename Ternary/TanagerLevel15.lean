import Ternary.TanagerLevel14

/-! Rounded depth and cardinality in dimension 15. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot15 : Quote 15 :=
  (((((((((Wigeon.line 15).scale 3009073720145173838080).plus
    ((Wigeon.pair 15 (by decide)).scale 424852733062812060160)).plus
    ((Wigeon.even 14 (by decide) (by decide)).lift.scale 70346415099463050240)).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.lift.lift.scale 997794031289440000)).plus
    ((Wigeon.pair 11 (by decide)).lift.lift.lift.lift.scale 27695859647591296)).plus
    (q9.lift.lift.lift.lift.lift.lift.scale 283813566535884)).plus
    (p7.lift.lift.lift.lift.lift.lift.lift.lift.scale 200994855005)).plus
    (cutc7.lift.lift.lift.lift.lift.lift.lift.lift.scale 26806240874)).plus
    ((from_depth eight).lift.lift.lift.lift.lift.lift.lift.scale 228368833380)

set_option maxHeartbeats 52000000 in
theorem depth15 : Depth 15 101114 :=
  round_down pot15 (1975079827123603200*16384) 1975079827123603200 101114 (by decide +kernel) (by decide +kernel)

theorem size15 {L : List (Box 15)} (h : Double L) : 23400 ≤ L.length := by
  have := sections (d:=14) (m:=12313) (fun _ g => size14 g) h
  have := depth15 L h
  omega

end Ternary.Tanager
