import Ternary.TanagerLevel13

/-! Rounded depth and cardinality in dimension 14. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot14 : Quote 14 :=
  ((((((((((Wigeon.line 14).scale 882066088465064448).plus
    ((Wigeon.even 14 (by decide) (by decide)).scale 184116566050165760)).plus
    ((Wigeon.pair 13 (by decide)).lift.scale 6318500839325312)).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.lift.scale 2733009283956864)).plus
    ((Wigeon.pair 11 (by decide)).lift.lift.lift.scale 127042259457024)).plus
    (q9.lift.lift.lift.lift.lift.scale 1152722836260)).plus
    (q8.lift.lift.lift.lift.lift.lift.scale 3347885088)).plus
    (p7.lift.lift.lift.lift.lift.lift.lift.scale 906855759)).plus
    (cutc7.lift.lift.lift.lift.lift.lift.lift.scale 175347378)).plus
    ((from_depth eight).lift.lift.lift.lift.lift.lift.scale 1602480780)

set_option maxHeartbeats 52000000 in
theorem depth14 : Depth 14 47385 :=
  round_down pot14 (1066098413318400*8192) 1066098413318400 47385 (by decide +kernel) (by decide +kernel)

theorem size14 {L : List (Box 14)} (h : Double L) : 12313 ≤ L.length := by
  have := sections (d:=13) (m:=6494) (fun _ g => size13 g) h
  have := depth14 L h
  omega

end Ternary.Tanager
