import Ternary.SandpiperSeven

/-! Lift the stronger seven-dimensional depth before rounding. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def t8 : Quote 8 := short 627 462 188 24 0 5166 (fun _ h => by have := extra8 h; omega)

def pot8 : Quote 8 :=
  (((((high.lift.lift.scale 252).plus (better7.lift.scale 22680)).plus
    ((even 8 (by decide) (by decide)).scale 267344)).plus (p7.lift.scale 9702)).plus
    (p8.scale 21675)).plus (t8.scale 6801)

set_option maxHeartbeats 13500000 in
theorem eight : Depth 8 310 :=
  round_down pot8 (158760*128) 158760 310 (by decide +kernel) (by decide +kernel)

def better8 := from_depth eight

end Ternary.Sandpiper
