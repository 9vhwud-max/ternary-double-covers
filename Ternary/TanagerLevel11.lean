import Ternary.TanagerLevel10

/-! Rounded depth and cardinality in dimension 11. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot11 : Quote 11 :=
  ((((((((Wigeon.line 11).scale 62799866997280).plus
    ((Wigeon.pair 11 (by decide)).scale 25743059095040)).plus
    (q9.lift.lift.scale 107579202864)).plus
    (p8.lift.lift.lift.scale 2545462926)).plus
    (q8.lift.lift.lift.scale 1826544606)).plus
    (p7.lift.lift.lift.lift.scale 107377081)).plus
    (cutc7.lift.lift.lift.lift.scale 105901348)).plus
    ((from_depth eight).lift.lift.lift.scale 1680107100)

set_option maxHeartbeats 52000000 in
theorem depth11 : Depth 11 4494 :=
  round_down pot11 (846773978400*1024) 846773978400 4494 (by decide +kernel) (by decide +kernel)

theorem size11 {L : List (Box 11)} (h : Double L) : 1819 ≤ L.length := by
  have := sections (d:=10) (m:=966) (fun _ g => size10 g) h
  have := depth11 L h
  omega

end Ternary.Tanager
