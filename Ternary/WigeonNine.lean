import Ternary.WigeonEight

/-! A nine-dimensional lower bound from seven independently checked prices. -/
namespace Ternary.Wigeon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
variable {d : Nat}

def bill9 : Quote 9 :=
  ((((((P.lift.lift.lift.scale 9).plus (R.lift.lift.scale 15)).plus
    ((pair 7 (by decide)).lift.lift.scale 152)).plus
    ((even 8 (by decide) (by decide)).lift.scale 1536)).plus
    ((pair 9 (by decide)).scale 14800)).plus ((line 9).scale 46696)).plus
    (D8.lift.scale 540)

set_option maxHeartbeats 6200000 in
theorem depth9 : Depth 9 788 :=
  round_down bill9 (3780*256) 3780 788 (by decide +kernel) (by decide +kernel)

def D9 := from_depth depth9

theorem lower9 {L : List (Box 9)} (h : Double L) : 510 ≤ L.length := by
  have := sections (d:=8) (m:=273) (fun _ g => lower8 g) h
  have := depth9 L h
  omega

end Ternary.Wigeon
