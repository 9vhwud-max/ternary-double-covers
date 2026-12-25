import Ternary.SandpiperTen

/-! Rounded depth and cardinality in dimension 11. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot11 : Quote 11 :=
  (((((((((pair 11 (by decide)).scale 443045330560).plus
    ((line 11).scale 1049141308880)).plus
    (high.lift.lift.lift.lift.lift.scale 108927)).plus
    (p7.lift.lift.lift.lift.scale 6644547)).plus
    (p8.lift.lift.lift.scale 42412344)).plus
    (q8.lift.lift.lift.scale 19057077)).plus
    (t9.lift.lift.scale 135748032)).plus
    (q9.lift.lift.scale 1648062423)).plus
    (better10.lift.scale 1646976240)

set_option maxHeartbeats 28000000 in
theorem eleven : Depth 11 4427 :=
  round_down pot11 (19763714880*1024) 19763714880 4427 (by decide +kernel) (by decide +kernel)

def better11 := from_depth eleven

theorem size11 {L : List (Box 11)} (h : Double L) : 1804 ≤ L.length := by
  have := sections (d:=10) (m:=959) (fun _ g => size10 g) h
  have := eleven L h
  omega

end Ternary.Sandpiper
