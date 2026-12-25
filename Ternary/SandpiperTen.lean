import Ternary.SandpiperNine

/-! Rounded depth and cardinality in dimension 10. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot10 : Quote 10 :=
  ((((((((line 10).scale 56885903200).plus
    (high.lift.lift.lift.lift.scale 36309)).plus
    (p7.lift.lift.lift.scale 1996995)).plus
    (p8.lift.lift.scale 9170876)).plus
    (q8.lift.lift.scale 6613035)).plus
    (t9.lift.scale 21799904)).plus
    (q9.lift.scale 311637501)).plus
    (better9.lift.scale 91498680)

set_option maxHeartbeats 28000000 in
theorem ten : Depth 10 1924 :=
  round_down pot10 (914986800*512) 914986800 1924 (by decide +kernel) (by decide +kernel)

def better10 := from_depth ten

theorem size10 {L : List (Box 10)} (h : Double L) : 959 ≤ L.length := by
  have := sections (d:=9) (m:=511) (fun _ g => Falcon.lower9 g) h
  have := ten L h
  omega

end Ternary.Sandpiper
