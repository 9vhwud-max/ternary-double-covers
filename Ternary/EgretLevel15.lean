import Ternary.EgretLevel14

/-! Rounded depth and cardinality in dimension 15. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot15 : Quote 15 :=
  ((((((((((Wigeon.line 15).scale 3332453707775838537472).plus
    ((Wigeon.pair 15 (by decide)).scale 459623477024555350528)).plus
    ((Wigeon.even 14 (by decide) (by decide)).lift.scale 46145296002368550400)).plus
    ((Wigeon.pair 13 (by decide)).lift.lift.scale 3627707195314472704)).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.lift.lift.scale 655990261792510848)).plus
    ((Wigeon.pair 11 (by decide)).lift.lift.lift.lift.scale 41345430138770688)).plus
    (q9.lift.lift.lift.lift.lift.lift.scale 271813044643308)).plus
    (p7.lift.lift.lift.lift.lift.lift.lift.lift.scale 273132499851)).plus
    (P.lift.lift.lift.lift.lift.lift.lift.lift.lift.scale 17825921028)).plus
    ((from_depth nine).lift.lift.lift.lift.lift.lift.scale 1587779720100)

set_option maxHeartbeats 28000000 in
theorem depth15 : Depth 15 100627 :=
  round_down pot15 (1961733599777952000*16384) 1961733599777952000 100627 (by decide +kernel) (by decide +kernel)

theorem size15 {L : List (Box 15)} (h : Double L) : 23285 ≤ L.length := by
  have := sections (d:=14) (m:=12252) (fun _ g => size14 g) h
  have := depth15 L h
  omega

end Ternary.Egret
