import Ternary.TanagerLevel11

/-! Rounded depth and cardinality in dimension 12. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot12 : Quote 12 :=
  (((((((((Wigeon.line 12).scale 1189052832456160).plus
    ((Wigeon.even 12 (by decide) (by decide)).scale 110607946285760)).plus
    ((Wigeon.pair 11 (by decide)).lift.scale 28467984437760)).plus
    (q9.lift.lift.lift.scale 111066915456)).plus
    (p8.lift.lift.lift.lift.scale 2388044934)).plus
    (q8.lift.lift.lift.lift.scale 1065677904)).plus
    (p7.lift.lift.lift.lift.lift.scale 84745059)).plus
    (cutc7.lift.lift.lift.lift.lift.scale 68557272)).plus
    ((from_depth eight).lift.lift.lift.lift.scale 803497590)

set_option maxHeartbeats 52000000 in
theorem depth12 : Depth 12 10028 :=
  round_down pot12 (4049627853600*2048) 4049627853600 10028 (by decide +kernel) (by decide +kernel)

theorem size12 {L : List (Box 12)} (h : Double L) : 3433 ≤ L.length := by
  have := sections (d:=11) (m:=1819) (fun _ g => size11 g) h
  have := depth12 L h
  omega

end Ternary.Tanager
