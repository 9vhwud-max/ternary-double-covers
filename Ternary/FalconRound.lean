import Ternary.FalconPrices

/-! Rounded section bound in dimension 8. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

def mix8 : Quote 8 :=
  (((((P.lift.lift.scale 441).plus (D7.lift.scale 4410)).plus
    ((even 8 (by decide) (by decide)).scale 59192)).plus (p7.lift.scale 1764)).plus
    (p8.scale 3408)).plus (q8.scale 180)

set_option maxHeartbeats 14000000 in
theorem at8 : Depth 8 307 :=
  round_down mix8 (26460*128) 26460 307 (by decide +kernel) (by decide +kernel)

def dp8 := from_depth at8

end Ternary.Falcon
