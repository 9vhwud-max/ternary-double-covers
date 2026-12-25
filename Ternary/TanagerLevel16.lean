import Ternary.TanagerLevel15

/-! Rounded depth and cardinality in dimension 16. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def pot16 : Quote 16 :=
  ((((((((((Wigeon.line 16).scale 4479490129648431260436353280).plus
    ((Wigeon.even 16 (by decide) (by decide)).scale 1186370962721146393355324160)).plus
    ((Wigeon.even 14 (by decide) (by decide)).lift.lift.scale 12485799112224220013911680)).plus
    ((Wigeon.pair 13 (by decide)).lift.lift.lift.scale 221070305249475514176960)).plus
    ((Wigeon.even 12 (by decide) (by decide)).lift.lift.lift.lift.scale 77272951988604402233280)).plus
    ((Wigeon.pair 11 (by decide)).lift.lift.lift.lift.lift.scale 5886252238953360193920)).plus
    (q9.lift.lift.lift.lift.lift.lift.lift.scale 25806436176814898220)).plus
    (p7.lift.lift.lift.lift.lift.lift.lift.lift.lift.scale 14786863909827542)).plus
    (cutc7.lift.lift.lift.lift.lift.lift.lift.lift.lift.scale 1978830106266783)).plus
    ((from_depth eight).lift.lift.lift.lift.lift.lift.lift.lift.scale 14126058240603210)

set_option maxHeartbeats 52000000 in
theorem depth16 : Depth 16 213759 :=
  round_down pot16 (1710396692788147645881600*32768) 1710396692788147645881600 213759 (by decide +kernel) (by decide +kernel)

theorem size16 {L : List (Box 16)} (h : Double L) : 44566 ≤ L.length := by
  have := sections (d:=15) (m:=23400) (fun _ g => size15 g) h
  have := depth16 L h
  omega

end Ternary.Tanager
