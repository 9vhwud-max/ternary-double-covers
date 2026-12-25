import Ternary.TanagerLevel12

/-! Rounded depth and cardinality in dimension 13. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot13 : Quote 13 :=
  ((((((((Wigeon.line 13).scale 168472392529194864).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.scale 6713368004125728)).plus
    (p9.lift.lift.lift.lift.scale 5128726260)).plus
    (q9.lift.lift.lift.lift.scale 2316694692324)).plus
    (q8.lift.lift.lift.lift.lift.scale 8255313747)).plus
    (p7.lift.lift.lift.lift.lift.lift.scale 2155670176)).plus
    (cutc7.lift.lift.lift.lift.lift.lift.scale 477039856)).plus
    ((from_depth eight).lift.lift.lift.lift.lift.scale 5237588259)

set_option maxHeartbeats 52000000 in
theorem depth13 : Depth 13 21956 :=
  round_down pot13 (290371893078960*4096) 290371893078960 21956 (by decide +kernel) (by decide +kernel)

theorem size13 {L : List (Box 13)} (h : Double L) : 6494 ≤ L.length := by
  have := sections (d:=12) (m:=3433) (fun _ g => size12 g) h
  have := depth13 L h
  omega

end Ternary.Tanager
