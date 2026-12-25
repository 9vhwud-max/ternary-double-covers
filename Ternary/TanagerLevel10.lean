import Ternary.TanagerStrict

/-! Rounded depth and cardinality in dimension 10. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def cutc7 : Quote 7 := short 999 814 492 216 48 16506 (by
  intro L h
  have u := (paid7 h).2.1
  unfold index at u; omega)

def pot10 : Quote 10 :=
  (((((((Wigeon.line 10).scale 18927942640).plus
    ((Wigeon.even 10 (by decide) (by decide)).scale 6354500896)).plus
    (p8.lift.lift.scale 6348522)).plus
    (q8.lift.lift.scale 7367418)).plus
    (p7.lift.lift.lift.scale 19317)).plus
    (cutc7.lift.lift.lift.scale 323124)).plus
    ((from_depth eight).lift.lift.scale 7383420)

set_option maxHeartbeats 52000000 in
theorem depth10 : Depth 10 1958 :=
  round_down pot10 (413471520*512) 413471520 1958 (by decide +kernel) (by decide +kernel)

theorem size10 {L : List (Box 10)} (h : Double L) : 966 ≤ L.length := by
  have := sections (d:=9) (m:=514) (fun _ g => size9 g) h
  have := depth10 L h
  omega

end Ternary.Tanager
