import Ternary.EgretLevel11

/-! Rounded depth and cardinality in dimension 12. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot12 : Quote 12 :=
  (((((((((Wigeon.line 12).scale 35872123952448).plus
    ((Wigeon.even 12 (by decide) (by decide)).scale 3978716087808)).plus
    ((Wigeon.pair 11 (by decide)).lift.scale 811204789248)).plus
    (p9.lift.lift.lift.scale 1594693848)).plus
    (q9.lift.lift.lift.scale 3296473260)).plus
    (q8.lift.lift.lift.lift.scale 25721460)).plus
    (p7.lift.lift.lift.lift.lift.scale 10058088)).plus
    (P.lift.lift.lift.lift.lift.lift.scale 822781)).plus
    ((from_depth depth10).lift.lift.scale 1700835360)

set_option maxHeartbeats 28000000 in
theorem depth12 : Depth 12 9961 :=
  round_down pot12 (153075182400*2048) 153075182400 9961 (by decide +kernel) (by decide +kernel)

theorem size12 {L : List (Box 12)} (h : Double L) : 3417 ≤ L.length := by
  have := sections (d:=11) (m:=1811) (fun _ g => size11 g) h
  have := depth12 L h
  omega

end Ternary.Egret
