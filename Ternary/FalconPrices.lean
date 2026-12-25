import Ternary.FalconNine

/-! Turn the five short inequalities into reusable prices. -/
namespace Ternary.Falcon
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

def p7 : Quote 7 :=
  short 209 162 84 24 0 2262 (fun _ h => by have := cut7 h; omega)

def p8 : Quote 8 :=
  short 403 294 76 24 0 2982 (fun _ h => by have := cut8 h; omega)

def q8 : Quote 8 :=
  short 383 294 116 16 0 3262 (fun _ h => by have := cut8 h; omega)

def p9 : Quote 9 :=
  short 151 110 44 8 0 1482 (fun _ h => by have := cut9 h; omega)

def q9 : Quote 9 :=
  short 131 102 28 8 0 1202 (fun _ h => by have := cut9 h; omega)

end Ternary.Falcon
