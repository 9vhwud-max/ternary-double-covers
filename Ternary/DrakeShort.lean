import Ternary.DrakeDepth

/-! A joint six-dimensional price leaves just eight excess sections at size 146. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
def base6 : Quote 6 := short 349 262 164 88 32 5150 (by
  intro L h
  have := six_price h
  have := Canary.price6 h
  omega)

def extra : Quote 7 := short 435 310 92 24 0 2802 (by
  intro L h
  have := extra7 h
  have := Hazel.base_price h
  omega)

theorem depth7 : Depth 7 106 :=
  round_down (base6.lift.plus extra) 640 10 106 (by decide +kernel) (by decide +kernel)

theorem narrow {L : List (Box 7)} (h : Double L) (s : L.length≤146) :
    1638≤W L ∧ W L≤1646 := by
  have := sections (d:=6) (m:=78) (fun _ g => Umber.lower6 g) h
  have := depth7 L h
  omega

end Ternary.Drake
