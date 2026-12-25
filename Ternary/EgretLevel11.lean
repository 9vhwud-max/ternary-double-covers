import Ternary.EgretLevel10

/-! Rounded depth and cardinality in dimension 11. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot11 : Quote 11 :=
  (((((((((Wigeon.line 11).scale 1680148736).plus
    ((Wigeon.pair 11 (by decide)).scale 695285248)).plus
    (p9.lift.lift.scale 401898)).plus
    (q9.lift.lift.scale 2474934)).plus
    (p8.lift.lift.lift.scale 60882)).plus
    (q8.lift.lift.lift.scale 19998)).plus
    (p7.lift.lift.lift.lift.scale 8379)).plus
    (P.lift.lift.lift.lift.lift.scale 1197)).plus
    ((from_depth depth10).lift.scale 4021920)

set_option maxHeartbeats 28000000 in
theorem depth11 : Depth 11 4462 :=
  round_down pot11 (36197280*1024) 36197280 4462 (by decide +kernel) (by decide +kernel)

theorem size11 {L : List (Box 11)} (h : Double L) : 1811 ≤ L.length := by
  have := sections (d:=10) (m:=962) (fun _ g => size10 g) h
  have := depth11 L h
  omega

end Ternary.Egret
