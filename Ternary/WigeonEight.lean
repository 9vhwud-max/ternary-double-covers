import Ternary.WigeonSeven

/-! Reuse the rounded price at all 24 sections. -/
namespace Ternary.Wigeon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
variable {d : Nat}

def bill8 : Quote 8 :=
  (((((P.lift.lift.scale 9).plus (R.lift.scale 12)).plus
    (D7.lift.scale 90)).plus ((pair 7 (by decide)).lift.scale 64)).plus
    ((even 8 (by decide) (by decide)).scale 528)).plus ((line 8).scale 3444)

set_option maxHeartbeats 3500000 in
theorem depth8 : Depth 8 306 :=
  round_down bill8 (540*128) 540 306 (by decide +kernel) (by decide +kernel)

def D8 := from_depth depth8

theorem lower8 {L : List (Box 8)} (h : Double L) : 273 ≤ L.length := by
  have := sections (d:=7) (m:=146) (fun _ g => lower7 g) h
  have := depth8 L h
  omega

end Ternary.Wigeon
