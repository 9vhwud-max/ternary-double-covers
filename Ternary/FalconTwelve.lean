import Ternary.FalconEleven

/-! Rounded section bound in dimension 12. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

def mix12 : Quote 12 :=
  ((((((((P.lift.lift.lift.lift.lift.lift.scale 822781).plus ((pair 11 (by decide)).lift.scale 811204789248)).plus
    ((even 12 (by decide) (by decide)).scale 3978716087808)).plus ((line 12).scale 35872123952448)).plus
    (p7.lift.lift.lift.lift.lift.scale 10058088)).plus (q8.lift.lift.lift.lift.scale 25721460)).plus
    (p9.lift.lift.lift.scale 1594693848)).plus (q9.lift.lift.lift.scale 3296473260)).plus
    (dp10.lift.lift.scale 1700835360)

set_option maxHeartbeats 14000000 in
theorem at12 : Depth 12 9849 :=
  round_down mix12 (153075182400*2048) 153075182400 9849 (by decide +kernel) (by decide +kernel)

theorem lower12 {L : List (Box 12)} (h : Double L) : 3395 ≤ L.length := by
  have := sections (d:=11) (m:=1801) (fun _ g => Ternary.Falcon.lower11 g) h
  have := at12 L h
  omega

end Ternary.Falcon
