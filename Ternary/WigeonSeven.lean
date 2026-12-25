import Ternary.WigeonQuote
import Ternary.UmberSix

/-! Round in dimension seven before lifting. The sum of all 21 sections is at most 12m-103. -/
namespace Ternary.Wigeon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
variable {d : Nat}

def P : Quote 6 := short 51 38 20 8 0 494 (fun _ h => by have := first h; omega)
def D : Quote 6 := short 129 98 68 40 16 2194 (fun _ h => second h)
def R : Quote 7 := short 1047 558 244 72 0 6890 (fun _ h => by have := seven_price h; omega)

def bill7 : Quote 7 := (P.lift.plus (D.lift.scale 2)).plus R

theorem depth7 : Depth 7 103 :=
  round_down bill7 640 10 103 (by decide +kernel) (by decide +kernel)

def D7 := from_depth depth7

theorem lower7 {L : List (Box 7)} (h : Double L) : 146 ≤ L.length := by
  have := sections (d:=6) (m:=78) (fun _ g => Umber.lower6 g) h
  have := depth7 L h
  omega

end Ternary.Wigeon
