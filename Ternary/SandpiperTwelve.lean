import Ternary.SandpiperEleven

/-! Rounded depth and cardinality in dimension 12. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot12 : Quote 12 :=
  (((((((((pair 11 (by decide)).lift.scale 41281841189760).plus
    ((even 12 (by decide) (by decide)).scale 207704097920320)).plus
    ((line 12).scale 1854717477285920)).plus
    (high.lift.lift.lift.lift.lift.lift.scale 5038917)).plus
    (p7.lift.lift.lift.lift.lift.scale 536923413)).plus
    (q8.lift.lift.lift.lift.scale 1428431823)).plus
    (t9.lift.lift.lift.scale 49561830144)).plus
    (q9.lift.lift.lift.scale 176355237501)).plus
    (better11.lift.scale 755029613520)

set_option maxHeartbeats 28000000 in
theorem twelve : Depth 12 9901 :=
  round_down pot12 (9835948886400*2048) 9835948886400 9901 (by decide +kernel) (by decide +kernel)

theorem size12 {L : List (Box 12)} (h : Double L) : 3403 ≤ L.length := by
  have := sections (d:=11) (m:=1804) (fun _ g => size11 g) h
  have := twelve L h
  omega

end Ternary.Sandpiper
