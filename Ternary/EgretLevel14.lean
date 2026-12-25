import Ternary.EgretLevel13

/-! Rounded depth and cardinality in dimension 14. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot14 : Quote 14 :=
  (((((((((Wigeon.line 14).scale 3319589821284937728).plus
    ((Wigeon.even 14 (by decide) (by decide)).scale 371524024397002752)).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.lift.scale 10521841913928576)).plus
    ((Wigeon.pair 11 (by decide)).lift.lift.lift.scale 106113060522624)).plus
    (q9.lift.lift.lift.lift.lift.scale 3149915729682)).plus
    (q8.lift.lift.lift.lift.lift.lift.scale 1931009466)).plus
    (p7.lift.lift.lift.lift.lift.lift.lift.scale 3812373972)).plus
    (P.lift.lift.lift.lift.lift.lift.lift.lift.scale 277613231)).plus
    ((from_depth nine).lift.lift.lift.lift.lift.scale 28968102492)

set_option maxHeartbeats 28000000 in
theorem depth14 : Depth 14 47132 :=
  round_down pot14 (2753128460839680*8192) 2753128460839680 47132 (by decide +kernel) (by decide +kernel)

theorem size14 {L : List (Box 14)} (h : Double L) : 12252 ≤ L.length := by
  have := sections (d:=13) (m:=6462) (fun _ g => size13 g) h
  have := depth14 L h
  omega

end Ternary.Egret
