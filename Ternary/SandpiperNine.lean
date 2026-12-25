import Ternary.SandpiperAuxiliary

/-! Only four excess boxes over the 27 section floors. -/
namespace Ternary.Sandpiper
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin

def t9 : Quote 9 := short 241 166 68 12 0 2258 (fun _ h => by have := auxiliary h; omega)

def pot9 : Quote 9 :=
  ((((((high.lift.lift.lift.scale 72618).plus (p7.lift.lift.scale 3449355)).plus
    (p8.lift.scale 10116262)).plus (q8.lift.scale 10859160)).plus
    (t9.scale 23501968)).plus (q9.scale 308639142)).plus
    (better8.lift.scale 32678100)

set_option maxHeartbeats 21000000 in
theorem nine : Depth 9 801 :=
  round_down pot9 (274496040*256) 274496040 801 (by decide +kernel) (by decide +kernel)

def better9 := from_depth nine

theorem close {L : List (Box 9)} (h : Double L) (p : L.length≤511) :
    L.length=511 ∧ 7371≤W L ∧ W L≤7375 := by
  have := sections (d:=8) (m:=273) (fun _ g => Wigeon.lower8 g) h
  have := nine L h; omega

end Ternary.Sandpiper
