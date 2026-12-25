import Ternary.FalconTen

/-! Rounded section bound in dimension 11. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

def mix11 : Quote 11 :=
  ((((((((P.lift.lift.lift.lift.lift.scale 1197).plus ((pair 11 (by decide)).scale 695285248)).plus
    ((line 11).scale 1680148736)).plus (p7.lift.lift.lift.lift.scale 8379)).plus
    (p8.lift.lift.lift.scale 60882)).plus (q8.lift.lift.lift.scale 19998)).plus
    (p9.lift.lift.scale 401898)).plus (q9.lift.lift.scale 2474934)).plus
    (dp10.lift.scale 4021920)

set_option maxHeartbeats 14000000 in
theorem at11 : Depth 11 4399 :=
  round_down mix11 (36197280*1024) 36197280 4399 (by decide +kernel) (by decide +kernel)

def dp11 := from_depth at11

theorem lower11 {L : List (Box 11)} (h : Double L) : 1801 ≤ L.length := by
  have := sections (d:=10) (m:=958) (fun _ g => Ternary.Falcon.lower10 g) h
  have := at11 L h
  omega

end Ternary.Falcon
